module

public import HeatProof.Frequency
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Identifying the Hilbert-valued L² Fourier transform on integrable data
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}



open scoped FourierTransform
open Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {f : ℝ → E}

theorem fourier_pair (hf : Integrable f) (φ : SchwartzMap ℝ ℂ) :
    (∫ t, (𝓕 φ) t • f t) = ∫ t, φ t • (𝓕 f) t := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    continuous_fourierChar continuous_inner φ.integrable hf

theorem fourier_L2_ae (hf : Integrable f) (h : MemLp f 2 volume) :
    (fun t : ℝ => 𝓕 (h.toLp f) t) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
      continuous_fourierChar continuous_inner hf
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hs ht
  have hg : HasCompactSupport (Complex.ofRealCLM ∘ g) := ht.comp_left rfl
  let φ := hg.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)
  have he : ∀ r : ℝ, φ r = (g r : ℂ) := fun _ => rfl
  change (∫ t, g t • (𝓕 (h.toLp f)) t) = ∫ t, g t • (𝓕 f) t
  simp_rw [← Complex.coe_smul,← he]
  rw [← Lp.toTemperedDistribution_apply,← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,← fourier_pair hf]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with t h using by rw [h]

theorem fourier_energy (hf : Integrable f) (h : MemLp f 2 volume) :
    Integrable (fun ν => ‖𝓕 f ν‖^2) ∧ (∫ ν, ‖𝓕 f ν‖^2) = ∫ r, ‖f r‖^2 := by
  have he := fourier_L2_ae hf h
  have hi : (fun ν => ‖𝓕 (h.toLp f) ν‖^2) =ᵐ[volume] (fun ν => ‖𝓕 f ν‖^2) :=
    he.mono fun ν hh => by simp only [hh]
  refine ⟨(norm_sq_integrable (Lp.memLp _)).congr hi,?_⟩
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  rw [← integral_congr_ae hi,← norm_sq_L2,Lp.norm_fourier_eq,norm_sq_toLp]

end HeatSelection
