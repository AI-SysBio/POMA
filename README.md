# POMA & LogiCA-POMA: Unified Discrete–Continuous Output Likelihoods for Biological Foundation Models

[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://www.python.org/downloads/)
[![PyTorch 2.1+](https://img.shields.io/badge/PyTorch-2.1%2B-ee4c2c.svg)](https://pytorch.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Companion: LogiCA](https://img.shields.io/badge/LogiCA-AI--SysBio%2FLogiCA-purple.svg)](https://github.com/AI-SysBio/LogiCA)
[![Manuscript](https://img.shields.io/badge/Manuscript-PDF-red.svg)](manuscript/POMA_manuscript.pdf)

Official code, data fetchers, and benchmarks for **Unified Discrete–Continuous Output Likelihoods for Biological Foundation Models**.

<p align="center">
  <img src="results/figures/fig1_poma_architecture.png" width="96%" alt="Comparison of Latent Contrastive, Point/Token Head, and POMA / LogiCA-POMA output-space probabilistic alignment"/>
</p>

---

## Overview: What POMA Does

Biological foundation models excel at zero-shot sequence scoring because they emit calibrated probability distributions directly over discrete tokens (amino acids, nucleotides, or chemical strings). Therapeutic discovery, however, requires reasoning over **continuous, noisy, partially observed, and antagonistic experimental assays**—such as pharmacokinetic clearance, aqueous solubility, binding affinity, hydrophobicity, thermal stability, and self-association—where improving potency frequently triggers developability liabilities.

Existing multimodal approaches typically break this native probabilistic interface by regressing point estimates (`MSE`), serializing floating-point measurements into text strings (whose probabilities depend on formatting and physical units), or pooling modalities into shared latent embeddings (which cannot condition on partially measured assay panels).

**POMA (*Probabilistic Output-space Multimodal Alignment*)** and its unified discrete–continuous extension **LogiCA-POMA** preserve calibrated likelihoods directly in each modality's native output space:

1. **Jacobian-Aware Coupled Output Densities**: Aligns biological encoders (`SELFormer`, `ChemBERTa`, `ESM-2`, `AntiBERTy`, `AbLang2-Paired`) and natural-language assay prompts (`Qwen3`) through monotone train-fitted coordinate transforms with exact analytical Jacobians, bounded (`Kumaraswamy`), censored (`Tobit`), overdispersed count (`ZINB`), and **low-rank + diagonal coupled multivariate densities** (`LowRankMVNDensityHead` and heavy-tailed `LowRankMVTDensityHead`).
2. **Exact Missing-Assay Inference & Zero-Retraining Schur Triage**: Uses the Woodbury matrix identity to evaluate exact joint likelihoods under arbitrary missing-assay subsets in $\mathcal{O}(|S|r^2 + r^3)$ time and update posterior distributions over expensive downstream assays given cheap early readouts—without retraining.
3. **Shared Last-Layer Bayesian Epistemic Closure (`POMA-Laplace`)**: Propagates a single shared last-layer Gauss–Newton parameter covariance directly into the same low-rank predictive factor, enabling millisecond few-shot clinical panel adaptation, validation-fitted adaptive covariance shrinkage under clonal-lineage shift, and out-of-distribution awareness at $1\times$ backbone inference cost.
4. **Decision-Aware Experimental Design & Coherent Sequence Sampling**: Connects coupled output uncertainty directly to cost-budgeted value-of-information screening (`EVSI/cost` and `VOI/cost` with certified replica-covariance branch-and-bound pruning) and exact-target Metropolis–Hastings (`Exact MH`, `Factor-Augmented MH`, and pilot-gated structure-adaptive global proposals) over discrete biological sequences.

---

## Headline Results

| Domain & Benchmark | Primary Metric | POMA / LogiCA-POMA | Key Baselines |
| :--- | :--- | :--- | :--- |
| **Small-Molecule ADMET** (22 TDC scaffold-split endpoints, 5 seeds) | Mean Rank ($\downarrow$) & Calibration | **#1 `3.45 ± 0.59`** (`POMA-Rank Hybrid`, `NLL 1.099`, `CRPS 0.419`, `95.8%` conf. cov.); **#1 sequence-only `3.73 ± 0.39`** (`SELFormer`, $p \le 0.0082$ vs. neural/ensemble baselines) | `Morgan+2D GBDT` (`4.91`), `SELFormer MSE` (`5.82`), `5× Ensemble` (`5.86`), `Regr. Transf.` (`8.95`) |
| **Molecular Optimization** (23 PMO oracles, 10k calls, 3 seeds) | Mean AUC Top-10 ($\uparrow$) | **`Graph GA + POMA-Rank`: `0.681 ± 0.005`** (`Sum 15.657`, beats `Graph GA live` on `22/23` tasks, $p = 1.3\times 10^{-5}$); controlled `SELFIES`: **`0.578`** | `Graph GA (live)` (`0.628`), `REINVENT` (`0.614`), `GP BO` (`0.571`) |
| **Clinical Antibody Transfer & Triage** (`GDPa1` 246 mAbs, `Jain 2017` 137 mAbs, `FLAb`) | Few-Shot Rank ($\downarrow$) & Wet-Lab Hit ($\uparrow$) | **#1 Rank `1.25`**; `POMA-Laplace` $k=4$ adaptation in **`6.7–30 ms`** (`1.596` NLL, `94.6%` Cov95); `MVT` cuts outlier Schur NLL `-55% / -82%`; **`65.0%`** wet-lab hit rate | `5× Ensemble` (`640 ms`, `1.844` NLL), `ICM-MOGP` (`1.644`), `Classifier Guidance` (`47.5%`) |
| **SARS-CoV-2 RBD Discovery & Unseen-Antigen 3-State** (`AIntibody` 686 mAbs, `AbRank`) | Co-Optimal AUROC / Ordinal AUC ($\uparrow$) | **`LogiCA-POMA`: `0.922` Co-Optimal AUROC** (`0.33` clinical flags in top-15), **`0.625` AbRank 3-state Ordinal AUC**, `POMA-ZINB` `89.6%` sub-nM `P@25` | `LogiCA Only` (`0.595` Ord., `2.93` flags), `AbLang2 Ridge` (`1.93` flags), `Regr. Transf.` (`0.572`) |
| **Cost-Budgeted Screening & Missingness** (`AIntibody` 354 complete & 686 sparse) | Confirmed Leads / 100u ($\uparrow$) & Speed | **`EVSI/cost`: `0.692 ± 0.138`** (complete pool, $p=0.047$ vs. non-Bayesian); **`Adaptive-EB VOI`: `0.544`** under 50% `MAR-Expensive` SPR missingness & **`285.7×` faster** than `MOGP-cKG` at `n_obs=256` | `Tuned MOGP-cKG` (`0.546` complete, `0.402` MAR-Exp, `6.82 s`), `Coupled Aleatoric` (`0.426`) |
| **Coherent Sequence Sampling & Pilot-Gated Fallback** (256-state exact & 5 wet-lab `FLAb` panels) | Exact TV Error ($\downarrow$) / Wet-Lab Hit ($\uparrow$) | **`Exact / Factor-Aug. MH`: `0.300 / 0.307` TV** (`-38%` vs. heuristic Gibbs `0.492`), **`30.2%` 5-panel FLAb hit rate** (`27.9%` vs. `23.1%` default `ProteinGuide`); pilot-gated fallback gives up to **`7.3×` ESS/100** | `Heuristic Gibbs` (`0.492` TV), `MOGP + qLogNEHVI` (`26.1%`), `BOAT` (`25.1%`), `ProteinGuide` (`23.1%` def. / `27.4%` LOCO) |
| **Cross-System Proteins & Cross-Lab Transfer** (27 `MTLMPO-2026` datasets; `GDPa1 -> Jain`) | Joint NLL / Event Brier ($\downarrow$) | **`1.254` Joint NLL** (wins `23/27` vs. Indep., `20/27` vs. Native BLL, $p \le 0.011$), **#1 `0.159` Joint-Event Brier**; Cross-Lab **`1.478` NLL & `61.8%` Top-10% hit** (beats all 9 `CA-MAP` configs) | `Native BLL-sPCA` (`1.429` NLL, `0.172` Brier), `Tuned MOGP` (`1.512`), `CA-MAP` (`>=1.577` NLL, `<=46.2%` Top-10%) |

Detailed per-dataset tables and diagnostics are stored in [`results/BENCHMARK_RESULTS_SUMMARY.md`](results/BENCHMARK_RESULTS_SUMMARY.md) and [`results/DATA_AND_DISTRIBUTION_AUDIT.md`](results/DATA_AND_DISTRIBUTION_AUDIT.md).

---

## Installation

POMA runs on standard Linux or macOS workstations with Python `>= 3.10`. A GPU accelerates foundation-model embedding extraction and end-to-end LoRA fine-tuning, while all downstream training, Bayesian Laplace inference, sampling, and figure generation scripts run deterministically on CPU (under `< 2 GB` RAM when `OMP_NUM_THREADS=1`).

```bash
git clone https://github.com/AI-SysBio/POMA.git
cd POMA

# Option A: Conda / Micromamba environment (recommended for RDKit + PyTorch)
conda create -n poma python=3.11 -y
conda activate poma
pip install -e ".[all]"

# Optional: couple directly with AI-SysBio/LogiCA and AI-SysBio/AbRank
pip install -e ".[logica,abrank]"

# Option B: Standard Python venv
python3 -m venv .venv
source .venv/bin/activate
pip install --upgrade pip
pip install -r requirements.txt
pip install -e . --no-deps
```

Verify the installation with the unit test suite (`23` tests covering Jacobians, Woodbury/Schur MVN & MVT identities, Tobit/Kumaraswamy/ZINB heads, Bayesian Laplace closure, EVSI/VOI bounds, exact MH invariance, adaptive shrinkage, pilot-gated fallback, all 23 PMO oracles, and the `LogiCA` bridge):

```bash
pytest tests/ -v
```

---

## Minimal Python Quickstart

```python
import torch
from poma.models.heads import LowRankMVNDensityHead, PretrainAnchoredLaplaceHead

# 1. Coupled low-rank + diagonal multivariate head over K = 6 assays (rank r = 3)
head = LowRankMVNDensityHead(hidden_dim=64, rank=3)
h = torch.randn(16, 6, 64)                      # (batch, K assays, hidden_dim)
y = torch.randn(16, 6)                          # transformed assay measurements
obs_mask = torch.rand(16, 6) > 0.3              # arbitrary missingness pattern
obs_mask[:, 0] = True                           # at least one observed assay per row

# Exact O(|S| r^2 + r^3) Woodbury log-likelihood under missing assays
nll = -head.log_prob_masked(h, y, obs_mask).mean()

# Zero-retraining Schur triage: condition assays [0, 1] on observed cheap assays [2, 3, 4, 5]
triage_mask = torch.tensor([[False, False, True, True, True, True]] * 4)
cond_mean, cond_cov = head.conditional_posterior(h[:4], y[:4], triage_mask)

# 2. Equip with closed-form pretrain-anchored Bayesian Laplace epistemic uncertainty
laplace = PretrainAnchoredLaplaceHead(head, prior_precision=3.0)
laplace.fit_laplace(h, y, obs_mask, update_mean=True, calibrate_scale=True)
unc = laplace.decompose_uncertainty(h[:4])      # aleatoric, epistemic & total variance

# 3. Optional: Plug POMA directly onto any AI-SysBio/LogiCA backbone (`LogiCA-POMA`)
from logica import LogiCA
from poma.logica_bridge import LogiCAPOMABridge

base = LogiCA.from_pretrained("facebook/esm2_t12_35M_UR50D", "HUBioDataLab/SELFormer")
logica_poma = LogiCAPOMABridge(base, num_assays=6, hidden_dim=128, rank=3, head_type="mvn")
```

---

## Fetching All Public Datasets

All raw datasets are stored outside Git under `data/raw/` (gitignored) and fetched automatically via a single idempotent downloader:

```bash
# Download and verify all public datasets (~1.2 GB total, including Bashour 2M repertoire)
python scripts/01_download_datasets.py

# Lighter download (~200 MB, skips the 578 MB Bashour native 2M-chain archive)
python scripts/01_download_datasets.py --skip-native-2m

# Download a specific subset only
python scripts/01_download_datasets.py --only tdc_admet,pmo,gdpa1,aintibody,mtlmpo_2026

# Verify local availability without downloading
python scripts/01_download_datasets.py --verify-only
```

### Public Data Sources Fetched Automatically

| Key (`--only`) | Benchmark / Dataset | Upstream Source | Approx. Size | Used By |
| :--- | :--- | :--- | :--- | :--- |
| `tdc_admet` | **TDC ADMET Group** (22 endpoints, official scaffold splits) | Harvard Dataverse (`4426004`) | 1.5 MB | `02`, `03`, `04`, `08`, `11–14a`, `16`, `18` |
| `pmo` | **PMO Benchmark** (ZINC250k + DRD2/GSK3b/JNK3/SA oracles) | Harvard Dataverse (`4170963` et al.) | 95 MB | `05`, `11`, `13`, `14b`, `18` |
| `gdpa1` | **Ginkgo GDPa1** (246 clinical mAbs × 13 assays + baselines) | `ginkgobioworks/prophet_ab` & `abdev-benchmark` | 2 MB | `02`, `03`, `06–08`, `10–14d`, `16–23` |
| `flab` | **GrayLab FLAb + Jain 2017** (137 clinical mAbs + 5 wet-lab panels) | `Graylab/FLAb` | 45 MB | `02`, `03`, `06`, `07`, `10–14d`, `18–23` |
| `bashour2024` | **Bashour et al. 2024** (repertoire developability corpus, 141k decontaminated) | `csi-greifflab/developability_profiling` | 650 MB (70 MB w/ `--skip-native-2m`) | `02`, `03`, `06`, `10`, `14c` |
| `aintibody` | **AIntibody 2026** (686 RBD mAbs + 32k display clones, CC BY 4.0) | Springer Nature *Nat. Biotech.* 2026 ESM | 12.6 MB | `10–14d`, `16–23` |
| `mtlmpo_2026` | **MTLMPO-2026** (27 multiparameter protein-engineering datasets) | Zenodo DOI `10.5281/zenodo.21512415` | 1.2 MB | `20`, `23` |
| `abrank` *(optional)* | **AbRank v2** (`<50%` Ag / `<80%` lineage 3-state affinity splits) | [`AI-SysBio/AbRank`](https://github.com/AI-SysBio/AbRank) / Kaggle `aurlienplissier/abrank` | ~207 MB | `10`, `14d`, `16`, `18`, `19` *(AbRank sub-blocks only)* |

> **Pretrained foundation backbones** (`HUBioDataLab/SELFormer`, `DeepChem/ChemBERTa-77M-MTR`, `facebook/esm2_t12_35M_UR50D`, `facebook/esm2_t30_150M_UR50D`, `Qwen/Qwen3-0.6B`, and `ablang2`) are downloaded automatically on first run from Hugging Face Hub and cached locally.
>
> **Note on AbRank**: All 7 benchmarks above download directly via public HTTPS with zero credentials. For the AbRank 3-state unseen-antigen evaluations (used in subsets of `scripts/10`, `14d`, `16`, `18`, `19`), `scripts/01_download_datasets.py` automatically resolves `ABRANK_DATA_DIR`, Kaggle `aurlienplissier/abrank` (via `kagglehub`), or `https://github.com/AI-SysBio/AbRank`.

---

## Reproducing the Paper Experiments

### Option 1: Staged Reproduction Script (Recommended)

A single portable shell driver ([`scripts/reproduce_all.sh`](scripts/reproduce_all.sh)) executes every stage in exact dependency order with low-memory single-process threading (`OMP_NUM_THREADS=1 MKL_NUM_THREADS=1`) and zero workstation-specific paths:

```bash
# Run the full pipeline end-to-end (tests -> data -> embeddings -> all benchmarks -> figures)
bash scripts/reproduce_all.sh

# Or execute individual stages:
bash scripts/reproduce_all.sh --stage tests     # Unit tests (22 tests, ~15 s)
bash scripts/reproduce_all.sh --stage fetch     # Fetch all public datasets into data/raw/
bash scripts/reproduce_all.sh --stage prep      # Zero-leakage splits + BioFM/LLM embeddings
bash scripts/reproduce_all.sh --stage core      # TDC ADMET, PMO, GDPa1/Jain, FLAb & robustness
bash scripts/reproduce_all.sh --stage scaleup   # LogiCA-POMA, Tobit/MVT/ZINB, RT & scaled pretraining
bash scripts/reproduce_all.sh --stage bayesian  # POMA-Laplace, EVSI/VOI, MH, MTLMPO-2026 & stress tests
bash scripts/reproduce_all.sh --stage figures   # Regenerate all 17 vector figures (PDF/SVG/PNG)
```

### Option 2: Regenerate Publication Figures Directly from Checked-In Results

All machine-readable experimental outputs (`results/*.json`) are checked into the repository, so you can immediately verify or regenerate every paper figure without re-running multi-hour training:

```bash
python scripts/09_generate_figures_and_tables.py
```

### Script-to-Paper Mapping

| Script | Experiment / Benchmark | Main Paper & Appendix Artifacts |
| :--- | :--- | :--- |
| `scripts/01_download_datasets.py` | Fetch & verify all public datasets into `data/raw/` | Section 2.1 |
| `scripts/02_curate_and_audit_distributions.py` | Zero-leakage splits (`<85%` Fv gate, 5-seed scaffolds) & skewness/covariance audit | Fig. 1a, Section 2.1, Appendix E |
| `scripts/03_extract_bio_and_prompt_embeddings.py` | Extract & cache `SELFormer`, `ChemBERTa`, `ESM-2`, `AntiBERTy`, `Qwen3` embeddings | Shared caches under `data/embeddings/` |
| `scripts/04_run_admet_benchmark.py` | 22-endpoint × 5-seed TDC ADMET benchmark, distributional heads & 5-property MVN | Fig. 1b, Tables 2 & 4, Appendix F |
| `scripts/05_run_pmo_optimization.py` | 23-oracle × 3-seed 10,000-call PMO molecular optimization | Fig. 1c, Table 3, Appendix F |
| `scripts/06_pretrain_and_finetune_antibodies.py` | Decontaminated repertoire pretraining $\to$ few-shot `GDPa1` & `Jain 2017` | Fig. 2a–b, Table 5, Appendix G |
| `scripts/07_run_antibody_guided_generation.py` | Multi-property clinical antibody editing & `FLAb` wet-lab hit enrichment | Fig. 2c, Table 6, Appendix G |
| `scripts/08_run_robustness_and_covariance_ablations.py` | Unit/prompt/Jacobian falsification, Schur imputation & PMI mixing stability | Fig. S1, Appendix E–G |
| `scripts/10_run_logica_poma_aintibody_abrank.py` | Unified `LogiCA-POMA` on `AbRank` (`<50%` Ag) & `AIntibody` RBD + `AbLang2` | Fig. 3a–d, Table 7, Appendix H |
| `scripts/11_run_icml_distributions_active_pmo_zinb.py` | `Tobit`, `Kumaraswamy`, `LowRankMVT`, `ZINB`, `Graph GA + POMA`, IMGT attention | Fig. 1c, Fig. S2, Appendix F–H |
| `scripts/12_run_mse_nll_and_gibbs_experiments.py` | 5-rung controlled MSE-vs-NLL ladder & 12-step iterative Gibbs CDR co-design | Fig. 3d, Table 7, Appendix H |
| `scripts/13_run_regression_transformer_all_tasks.py` | `Regression Transformer` baseline across all 5 benchmark suites | Tables 2–7 |
| `scripts/14a`–`14d_scaleup_*.py` | Multi-token pretraining (`48k` compounds, `142k` antibodies), `Graph GA`, `AbRank`/`AIntibody` | Tables 2–7, pretrained checkpoints for `16–23` |
| `scripts/15_gpu_cluster_scaleup.py` & `run_gpu_cluster.sh` | Optional multi-GPU (`torchrun` / SLURM) end-to-end LoRA foundation fine-tuning | Appendix N |
| `scripts/16_run_joint_gibbs_and_dependency_maps.py` | Joint $(X, Y)$ blocked Gibbs sampling & analytical sequence/assay dependency maps | Table 8, Fig. S3, Appendix H |
| `scripts/17_run_reviewer_ablations.py` | Covariance rank vs. Cholesky, semantic prompt vs. 1-hot LOAO & mixing sensitivity | Fig. S4, Appendix I |
| `scripts/18_run_bayesian_laplace_epistemic.py` | `POMA-Laplace`: OOD detection, differential cancellation, $30\,\mathrm{ms}$ few-shot & Thompson sampling | Fig. S5, Appendix J |
| `scripts/19_run_rigorous_bayesian_decisions.py` | Correlation MOBO vs. `MOGP + qNEHVI`, `Subsampled NTK-BLL`, $k=4$ calibration & tiered costs | Table 9, Fig. S6, Appendix J |
| `scripts/20_run_decision_evsi_mh_and_multiprotein.py` | `EVSI/cost` screening, 5-panel `FLAb` vs. `BOAT`, 27-protein `MTLMPO-2026` & regret certificates | Fig. 4a,c, Figs. S7–S8, Appendix K–L |
| `scripts/21_run_v43_voi_cov_sampling_camap.py` | Full 686-mAb `VOI/cost`, 4-treatment covariance, exact MH vs. `ProteinGuide`, epistasis & `CA-MAP` | Fig. 4a,b,d, Figs. S9–S10, Appendix M |
| `scripts/22_run_scaling_sensitivity_and_lora_audit.py` | 32k-clone & `n_obs=256` scaling vs. `MOGP-cKG`, Adaptive-EB parity, grid sweeps & LoRA Laplace | Fig. S11, Tables S41–S43, Appendix M |
| `scripts/23_run_missingness_bll_shrinkage_v6_audit.py` | Missingness stress tests, native `MTLMPO` BLL/MCD Pareto, adaptive shrinkage & pilot-gated fallback | Fig. 5, Tables S44–S47, Appendix M |
| `scripts/09_generate_figures_and_tables.py` | Generate all 17 publication-ready vector figures (PDF/SVG/600-DPI PNG) | Main Figs. 1–5, Appendix Figs. S1–S12 |

> Intermediate checkpoints for resumable runs (`scripts/18`–`23`) are written to the gitignored `checkpoints/` directory inside the repository (overridable via `POMA_*_CKPT_DIR` environment variables).

### Multi-GPU LoRA Fine-Tuning (Optional)

For end-to-end multi-GPU `bfloat16` + LoRA fine-tuning of the underlying foundation backbones (`SELFormer`, `ChemBERTa`, `ESM-2`, `AbLang2-Paired`, `Qwen3`) via `torchrun` or SLURM:

```bash
bash scripts/run_gpu_cluster.sh    # or: sbatch scripts/run_gpu_cluster.sh
```

---

## Repository Structure

```text
POMA/
├── configs/
│   └── poma_benchmark.yaml            # Canonical endpoints, transforms, prompts & decontamination rules
├── src/poma/
│   ├── config.py                      # Repo paths, YAML loader & multi-mode natural-language prompts
│   ├── logica_bridge.py               # Modular bridge coupling any `AI-SysBio/LogiCA` BioFM with POMA heads
│   ├── data/
│   │   ├── download.py                # Idempotent public HTTPS fetcher (all 7 public suites + AbRank/Kaggle)
│   │   ├── transforms.py              # Train-only monotone CoordinateTransform + exact Jacobians
│   │   ├── admet.py                   # 22 TDC ADMET curation, 5-seed scaffold splits & SELFIES
│   │   ├── antibodies.py              # GDPa1, Jain 2017 & <85%-Fv-decontaminated Bashour repertoire
│   │   ├── aintibody_abrank.py        # AIntibody (686 RBD mAbs, 32k display) & AbRank 3-state curation
│   │   └── pmo_oracles.py             # Self-contained 23-oracle PMO evaluator (10,000-call AUC Top-10)
│   ├── models/
│   │   ├── heads.py                   # Gaussian, Student-t, GMM, Tobit, Kumaraswamy, ZINB, LowRankMVN/MVT,
│   │   │                              # PretrainAnchoredLaplaceHead, AdaptiveCovarianceShrinkage & VOI/EVSI
│   │   ├── losses.py                  # Masked-coordinate NLL, PMI-centered ranking, SoftRank & CRPS
│   │   ├── architecture.py            # POMAModel, CrossAssayContextualizer & IMGT RegionalSubsequenceProjector
│   │   ├── logica_poma.py             # Unified LogiCA-POMA, exact/factor-augmented/pilot-gated MH samplers
│   │   └── encoders.py                # SELFormer, ChemBERTa, ESM-2, AntiBERTy, AbLang2-Paired & Qwen3
│   └── metrics/
│       └── evaluation.py              # MAE/Spearman/AUROC/AUPRC, NLL, CRPS, ECE, Conformal, Energy & Variogram
├── scripts/
│   ├── reproduce_all.sh               # Portable stage-by-stage end-to-end reproduction runner
│   ├── 01_download_datasets.py        # Automated public dataset downloader & verifier
│   ├── 02_... through 23_...          # Modular curation, benchmark, Bayesian & stress-test scripts
│   ├── 09_generate_figures_and_tables.py # Publication figure generator (PDF/SVG/PNG)
│   └── run_gpu_cluster.sh             # Optional SLURM / torchrun multi-GPU LoRA launcher
├── results/
│   ├── BENCHMARK_RESULTS_SUMMARY.md   # Consolidated tables across all benchmarks and stress tests
│   ├── DATA_AND_DISTRIBUTION_AUDIT.md # Empirical dataset counts, normality & correlation diagnostics
│   ├── *.json                         # Machine-readable benchmark outputs
│   └── figures/                       # Vector PDF, SVG & 600-DPI PNG figures (17 figures)
├── tests/
│   ├── test_poma_core.py              # 22 pytest unit tests for core math, heads, samplers & PMO oracles
│   └── test_logica_bridge.py          # Unit tests for the modular LogiCA <-> POMA bridge
├── CITATION.cff                       # Citation metadata
├── pyproject.toml                     # Package metadata & dependencies
├── requirements.txt                   # Pip requirements
└── LICENSE                            # MIT License
```

---

## Related Repositories

- **[AI-SysBio/LogiCA](https://github.com/AI-SysBio/LogiCA)**: Core 1D discrete native-logit contrastive alignment toolbox for Biological Foundation Models.
- **[AI-SysBio/AbRank](https://github.com/AI-SysBio/AbRank)**: Zero-leakage 3-state antibody–antigen & nanobody affinity ranking benchmark ([Kaggle](https://www.kaggle.com/datasets/aurlienplissier/abrank)).

---

## Citation

If you use POMA or LogiCA-POMA in your research, please cite:

```bibtex
@article{pelissier2026poma,
  title   = {Unified Discrete--Continuous Output Likelihoods for Biological Foundation Models},
  author  = {Pelissier, Aurelien},
  year    = {2026},
  note    = {Preprint. Code available at https://github.com/AI-SysBio/POMA}
}
```
