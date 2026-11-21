"""Idempotent local HTTPS dataset retriever for POMA benchmarks.

Downloads all public benchmark datasets locally under `data/raw/`:
1. TDC ADMET Benchmark Group (22 datasets + official scaffold splits; Harvard Dataverse)
2. PMO Molecular Optimization assets (ZINC250k + DRD2/GSK3b/JNK3/SA-score models; Harvard Dataverse)
3. Ginkgo PROPHET-Ab / Arsiwala et al. 2025 (`ginkgo-datapoints/GDPa1` + abdev baselines)
4. GrayLab FLAb / FLAb2 + Jain et al. 2017 clinical antibody landscape
5. Bashour et al. 2024 native & engineered antibody developability cartography
6. AIntibody 2026 (Erasmus et al., Nature Biotechnology 2026, CC BY 4.0)
7. MTLMPO-2026 (Herrera-Rocha et al., 27 multiparameter protein datasets; Zenodo DOI 10.5281/zenodo.21512415)
8. AbRank 3-state paired affinity benchmark (optional companion repo / `ABRANK_DIR`)
"""

from __future__ import annotations

import os
import shutil
import subprocess
import urllib.request
import zipfile
from pathlib import Path
from typing import Any

from poma.config import RAW_DATA_DIR, load_config

USER_AGENT = "Mozilla/5.0 (X11; Linux x86_64) POMA-Research-Pipeline/1.0"

AINTIBODY_XLSX_URL = (
    "https://static-content.springer.com/esm/art%3A10.1038%2Fs41587-026-03238-6/"
    "MediaObjects/41587_2026_3238_MOESM4_ESM.xlsx"
)
MTLMPO_ZENODO_RECORD = "21512415"
MTLMPO_DATASETS_URL = f"https://zenodo.org/api/records/{MTLMPO_ZENODO_RECORD}/files/Datasets.zip/content"
MTLMPO_CATALOGS_URL = f"https://zenodo.org/api/records/{MTLMPO_ZENODO_RECORD}/files/Catalogs.zip/content"


def download_url(url: str, dest: Path, min_bytes: int = 200) -> Path:
    """Download an HTTPS URL to `dest` atomically if not already cached."""
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists() and dest.stat().st_size >= min_bytes:
        return dest

    tmp_path = dest.with_suffix(dest.suffix + ".part")
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=180) as resp, tmp_path.open("wb") as out_fh:
        shutil.copyfileobj(resp, out_fh, length=1024 * 1024)

    size = tmp_path.stat().st_size
    if size < min_bytes:
        tmp_path.unlink(missing_ok=True)
        raise RuntimeError(
            f"Downloaded file {dest.name} from {url} is unexpectedly small ({size} bytes)."
        )
    tmp_path.replace(dest)
    return dest


def download_tdc_admet(raw_dir: Path = RAW_DATA_DIR, cfg: dict[str, Any] | None = None) -> Path:
    """Download and extract the official TDC ADMET Benchmark Group (22 datasets)."""
    cfg = cfg or load_config()
    dv_id = cfg["tdc_admet"]["dataverse_id"]
    out_dir = raw_dir / "tdc_admet"
    out_dir.mkdir(parents=True, exist_ok=True)

    zip_path = out_dir / "admet_group.zip"
    marker = out_dir / ".extracted_ok"
    if marker.exists():
        return out_dir

    url = f"https://dataverse.harvard.edu/api/access/datafile/{dv_id}"
    download_url(url, zip_path, min_bytes=1_000_000)
    with zipfile.ZipFile(zip_path, "r") as zf:
        zf.extractall(out_dir)
    marker.write_text("ok\n", encoding="utf-8")
    return out_dir


def download_pmo_assets(raw_dir: Path = RAW_DATA_DIR, cfg: dict[str, Any] | None = None) -> Path:
    """Download ZINC250k and pretrained PMO oracle artifacts from Harvard Dataverse."""
    cfg = cfg or load_config()
    dv_ids = cfg["pmo"]["dataverse_ids"]
    out_dir = raw_dir / "pmo"
    out_dir.mkdir(parents=True, exist_ok=True)

    filenames = {
        "zinc": ("zinc.tab", 5_000_000),
        "fpscores": ("fpscores.pkl", 10_000),
        "drd2_current": ("drd2_current.pkl", 10_000),
        "jnk3_current": ("jnk3_current.pkl", 10_000),
        "gsk3b_current": ("gsk3b_current.pkl", 10_000),
    }
    for key, (fname, min_b) in filenames.items():
        dv_id = dv_ids[key]
        url = f"https://dataverse.harvard.edu/api/access/datafile/{dv_id}"
        download_url(url, out_dir / fname, min_bytes=min_b)
    return out_dir


def download_gdpa1(raw_dir: Path = RAW_DATA_DIR, cfg: dict[str, Any] | None = None) -> Path:
    """Download Ginkgo PROPHET-Ab GDPa1 clinical antibody developability dataset & domain baselines
    from the official public Ginkgo GitHub repositories (`prophet_ab` and `abdev-benchmark`)."""
    out_dir = raw_dir / "gdpa1"
    out_dir.mkdir(parents=True, exist_ok=True)

    prophet_base = "https://raw.githubusercontent.com/ginkgobioworks/prophet_ab/main"
    abdev_base = "https://raw.githubusercontent.com/ginkgobioworks/abdev-benchmark/main"

    public_files = [
        (f"{prophet_base}/data/GDPa1_v1.2_20250814.csv", out_dir / "GDPa1_v1.2_20250814.csv", 50_000),
        (f"{prophet_base}/data/GDPa1_v1.2_20250814_full.xlsx", out_dir / "GDPa1_v1.2_20250814_full.xlsx", 50_000),
        (f"{prophet_base}/notebooks/thresholds_preprint.csv", out_dir / "thresholds_preprint.csv", 100),
        (f"{prophet_base}/LICENSE", out_dir / "LICENSE", 100),
        (f"{abdev_base}/data/features/processed_features/GDPa1/TAP.csv", out_dir / "features" / "TAP.csv", 1_000),
        (f"{abdev_base}/data/features/processed_features/GDPa1/Aggrescan3D.csv", out_dir / "features" / "Aggrescan3D.csv", 1_000),
        (f"{abdev_base}/data/features/processed_features/GDPa1/AntiFold.csv", out_dir / "features" / "AntiFold.csv", 1_000),
        (f"{abdev_base}/data/features/processed_features/GDPa1/DeepViscosity.csv", out_dir / "features" / "DeepViscosity.csv", 1_000),
        (f"{abdev_base}/data/features/processed_features/GDPa1/MOE_properties.csv", out_dir / "features" / "MOE_properties.csv", 1_000),
        (f"{abdev_base}/data/features/processed_features/GDPa1/Saprot_VH.csv", out_dir / "features" / "Saprot_VH.csv", 1_000),
    ]
    for url, target, min_b in public_files:
        download_url(url, target, min_bytes=min_b)
    return out_dir


def download_flab(raw_dir: Path = RAW_DATA_DIR, cfg: dict[str, Any] | None = None) -> Path:
    """Clone GrayLab FLAb benchmark repository (includes Jain 2017 + 5 wet-lab fitness panels)."""
    cfg = cfg or load_config()
    repo_url = cfg["antibodies"]["flab_repo"]
    out_dir = raw_dir / "flab"
    if (out_dir / "data").exists():
        return out_dir

    out_dir.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        ["git", "clone", "--depth", "1", repo_url, str(out_dir)],
        check=True,
    )
    return out_dir


def download_bashour_developability(
    raw_dir: Path = RAW_DATA_DIR,
    include_full_native_2m: bool = True,
    cfg: dict[str, Any] | None = None,
) -> Path:
    """Download Bashour et al. (2024) computed sequence & structure developability tables."""
    cfg = cfg or load_config()
    base = cfg["antibodies"]["bashour_base_media"]
    out_dir = raw_dir / "bashour2024"
    out_dir.mkdir(parents=True, exist_ok=True)

    rel_files = [
        ("mAbs/developability-thera.csv", 10_000),
        ("mAbs/AbChain_whole_mAbs_developability_final.csv", 10_000),
        ("mAbs/AbStruc_whole_mAbs_developability_paired.csv", 10_000),
        ("crystal/AbChain_crystal_dataset.csv", 10_000),
        ("crystal/aligned_crystal_dataset.csv", 10_000),
        ("kymouse/developability-humanised.csv", 10_000),
        ("mutated/AbChain_mutated_full_developability.csv", 100_000),
        ("mutated/AbStruc_mutated_cdrs_developability_igfold_63K.csv", 100_000),
    ]
    if include_full_native_2m:
        rel_files.append(("native/AbChain_native_developability_final.csv.zip", 100_000_000))
        rel_files.append(("native/AbStruc_native_developability_final.csv.zip", 50_000_000))

    for rel_path, min_b in rel_files:
        dest = out_dir / rel_path
        download_url(f"{base}/{rel_path}", dest, min_bytes=min_b)

    return out_dir


def download_aintibody(raw_dir: Path = RAW_DATA_DIR, cfg: dict[str, Any] | None = None) -> Path:
    """Download AIntibody 2026 (Erasmus et al., Nature Biotechnology 2026, CC BY 4.0) Excel supplement."""
    ain_dir = raw_dir / "aintibody"
    ain_dir.mkdir(parents=True, exist_ok=True)
    ain_xlsx = ain_dir / "41587_2026_3238_MOESM4_ESM.xlsx"
    if not ain_xlsx.exists():
        download_url(AINTIBODY_XLSX_URL, ain_xlsx, min_bytes=1_000_000)
    return ain_dir


def download_mtlmpo_2026(raw_dir: Path = RAW_DATA_DIR, cfg: dict[str, Any] | None = None) -> Path:
    """Download and extract all 27 MTLMPO-2026 protein-engineering datasets from Zenodo (DOI 10.5281/zenodo.21512415)."""
    out_dir = raw_dir / "mtlmpo_2026"
    out_dir.mkdir(parents=True, exist_ok=True)
    cleaned_dir = out_dir / "cleaned_data"
    catalog_dir = out_dir / "catalog"

    if cleaned_dir.exists() and len(list(cleaned_dir.glob("*.csv"))) >= 27 and catalog_dir.exists():
        return out_dir

    datasets_zip = out_dir / "Datasets.zip"
    catalogs_zip = out_dir / "Catalogs.zip"
    download_url(MTLMPO_DATASETS_URL, datasets_zip, min_bytes=500_000)
    download_url(MTLMPO_CATALOGS_URL, catalogs_zip, min_bytes=10_000)

    with zipfile.ZipFile(datasets_zip, "r") as zf:
        zf.extractall(out_dir)
    with zipfile.ZipFile(catalogs_zip, "r") as zf:
        zf.extractall(out_dir)

    # Normalize nested folder layouts if Zenodo zip wraps files in a subfolder
    if not cleaned_dir.exists():
        for cand in out_dir.rglob("*.csv"):
            if cand.parent.name == "cleaned_data":
                shutil.move(str(cand.parent), str(cleaned_dir))
                break
        if not cleaned_dir.exists():
            cleaned_dir.mkdir(parents=True, exist_ok=True)
            for csv_file in out_dir.rglob("*.csv"):
                if csv_file.parent != cleaned_dir:
                    shutil.copy2(csv_file, cleaned_dir / csv_file.name)

    if not catalog_dir.exists():
        for cand in out_dir.rglob("*.json"):
            if cand.parent.name == "catalog":
                shutil.move(str(cand.parent), str(catalog_dir))
                break

    return out_dir


def download_abrank(raw_dir: Path = RAW_DATA_DIR, cfg: dict[str, Any] | None = None) -> Path:
    """Locate or fetch AbRank v2 3-state paired affinity benchmark splits into `data/raw/abrank/`.

    Search order:
    1. Existing files in `data/raw/abrank/` (`assays_kd.tsv` + `unseen_ag/*.tsv`).
    2. Local directory specified by `ABRANK_DATA_DIR` or `ABRANK_DIR` (or sibling `../AbRank`).
    3. Kaggle dataset `aurlienplissier/abrank` via `kagglehub` (when installed & authenticated).
    4. Shallow clone of `https://github.com/AI-SysBio/AbRank.git` (when accessible).
    """
    abrank_dir = raw_dir / "abrank"
    abrank_dir.mkdir(parents=True, exist_ok=True)
    kd_dst = abrank_dir / "assays_kd.tsv"
    sp_dst = abrank_dir / "unseen_ag"

    if kd_dst.exists() and sp_dst.exists() and any(sp_dst.glob("*.tsv")):
        return abrank_dir

    candidate_roots: list[Path] = []
    for env_key in ("ABRANK_DATA_DIR", "ABRANK_DIR"):
        env_val = os.environ.get(env_key)
        if env_val:
            candidate_roots.append(Path(env_val).expanduser())
    candidate_roots.append(raw_dir.parents[2] / "AbRank")
    candidate_roots.append(raw_dir.parents[2] / "Abrank")
    candidate_roots.append(abrank_dir / "repo")

    def _link_from_benchmark(bench_dir: Path) -> bool:
        kd_src = bench_dir / "assays_kd.tsv"
        sp_src = bench_dir / "splits" / "unseen_ag"
        if not (kd_src.exists() and sp_src.exists()):
            return False
        if not kd_dst.exists():
            kd_dst.symlink_to(kd_src.resolve())
        sp_dst.mkdir(parents=True, exist_ok=True)
        for sp_file in sp_src.glob("*.tsv"):
            target = sp_dst / sp_file.name
            if not target.exists():
                target.symlink_to(sp_file.resolve())
        return True

    for root in candidate_roots:
        if _link_from_benchmark(root) or _link_from_benchmark(root / "data" / "benchmark"):
            return abrank_dir

    # Try Kaggle (`aurlienplissier/abrank`) via kagglehub if installed
    try:
        import kagglehub

        kaggle_root = Path(kagglehub.dataset_download("aurlienplissier/abrank"))
        if _link_from_benchmark(kaggle_root) or _link_from_benchmark(kaggle_root / "benchmark"):
            return abrank_dir
    except Exception:
        pass

    # Attempt shallow clone if repository is accessible without interactive credentials
    repo_dir = abrank_dir / "repo"
    if not repo_dir.exists():
        env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
        res = subprocess.run(
            ["git", "clone", "--depth", "1", "https://github.com/AI-SysBio/AbRank.git", str(repo_dir)],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            _link_from_benchmark(repo_dir / "data" / "benchmark")

    if not (kd_dst.exists() and sp_dst.exists() and any(sp_dst.glob("*.tsv"))):
        print(
            "  [Note] AbRank benchmark splits were not found automatically.\n"
            "         All other 7 public benchmarks work without AbRank. To enable AbRank evaluations,\n"
            "         clone or download the AbRank benchmark (`assays_kd.tsv` and `splits/unseen_ag/*.tsv`)\n"
            "         and either set `ABRANK_DIR=/path/to/Abrank` or place files in `data/raw/abrank/`."
        )
    return abrank_dir


def download_aintibody_and_abrank(
    raw_dir: Path = RAW_DATA_DIR,
    cfg: dict[str, Any] | None = None,
) -> dict[str, Path]:
    """Backwards-compatible helper downloading AIntibody (always public) and locating AbRank."""
    return {
        "aintibody": download_aintibody(raw_dir, cfg),
        "abrank": download_abrank(raw_dir, cfg),
    }


def verify_datasets(raw_dir: Path = RAW_DATA_DIR) -> dict[str, tuple[bool, str]]:
    """Inspect local availability of all 8 benchmark dataset families under `data/raw/`."""
    checks: dict[str, tuple[bool, str]] = {}
    checks["tdc_admet"] = (
        (raw_dir / "tdc_admet" / ".extracted_ok").exists(),
        str(raw_dir / "tdc_admet"),
    )
    pmo_files = ["zinc.tab", "fpscores.pkl", "drd2_current.pkl", "jnk3_current.pkl", "gsk3b_current.pkl"]
    checks["pmo"] = (
        all((raw_dir / "pmo" / f).exists() for f in pmo_files),
        str(raw_dir / "pmo"),
    )
    checks["gdpa1"] = (
        (raw_dir / "gdpa1" / "GDPa1_v1.2_20250814.csv").exists(),
        str(raw_dir / "gdpa1"),
    )
    checks["flab"] = (
        (raw_dir / "flab" / "data").exists(),
        str(raw_dir / "flab"),
    )
    checks["bashour2024"] = (
        (raw_dir / "bashour2024" / "mAbs" / "developability-thera.csv").exists(),
        str(raw_dir / "bashour2024"),
    )
    checks["aintibody"] = (
        (raw_dir / "aintibody" / "41587_2026_3238_MOESM4_ESM.xlsx").exists(),
        str(raw_dir / "aintibody"),
    )
    mtlmpo_csvs = list((raw_dir / "mtlmpo_2026" / "cleaned_data").glob("*.csv")) if (raw_dir / "mtlmpo_2026" / "cleaned_data").exists() else []
    checks["mtlmpo_2026"] = (
        len(mtlmpo_csvs) >= 27,
        f"{raw_dir / 'mtlmpo_2026'} ({len(mtlmpo_csvs)}/27 CSVs)",
    )
    abrank_ok = (raw_dir / "abrank" / "assays_kd.tsv").exists() or (
        raw_dir / "abrank" / "repo" / "data" / "benchmark" / "assays_kd.tsv"
    ).exists()
    checks["abrank"] = (abrank_ok, str(raw_dir / "abrank"))
    return checks


ALL_DATASET_KEYS = (
    "tdc_admet",
    "pmo",
    "gdpa1",
    "flab",
    "bashour2024",
    "aintibody",
    "mtlmpo_2026",
    "abrank",
)


def download_all(
    raw_dir: Path = RAW_DATA_DIR,
    include_full_native_2m: bool = True,
    only: set[str] | None = None,
) -> dict[str, Path]:
    """Download all (or selected) POMA benchmark datasets locally."""
    cfg = load_config()
    selected = set(ALL_DATASET_KEYS) if only is None else only
    unknown = selected - set(ALL_DATASET_KEYS)
    if unknown:
        raise ValueError(f"Unknown dataset key(s): {sorted(unknown)}. Valid keys: {ALL_DATASET_KEYS}")

    steps = [
        ("tdc_admet", "TDC ADMET Benchmark Group (22 datasets)", lambda: download_tdc_admet(raw_dir, cfg)),
        ("pmo", "PMO Oracles & ZINC250k", lambda: download_pmo_assets(raw_dir, cfg)),
        ("gdpa1", "Ginkgo PROPHET-Ab GDPa1 clinical antibody dataset", lambda: download_gdpa1(raw_dir, cfg)),
        ("flab", "GrayLab FLAb wet-lab panels & Jain 2017", lambda: download_flab(raw_dir, cfg)),
        (
            "bashour2024",
            "Bashour et al. 2024 antibody developability cartography",
            lambda: download_bashour_developability(raw_dir, include_full_native_2m=include_full_native_2m, cfg=cfg),
        ),
        ("aintibody", "AIntibody 2026 SARS-CoV-2 RBD benchmark (Nature Biotech.)", lambda: download_aintibody(raw_dir, cfg)),
        ("mtlmpo_2026", "MTLMPO-2026 27-protein benchmark (Zenodo 21512415)", lambda: download_mtlmpo_2026(raw_dir, cfg)),
        ("abrank", "AbRank 3-state paired affinity benchmark (optional)", lambda: download_abrank(raw_dir, cfg)),
    ]
    active = [(k, desc, fn) for k, desc, fn in steps if k in selected]
    paths: dict[str, Path] = {}
    for idx, (key, desc, fn) in enumerate(active, 1):
        print(f"[{idx}/{len(active)}] Fetching {desc}...")
        paths[key] = fn()
    return paths
