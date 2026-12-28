import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Pending.ProjectionHalfPlane
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealInduction
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogJoint
import Hilbert16.OneRateLayers.PathSupply.Pending.TaylorExtensionSmooth
import Hilbert16.OneRateLayers.PathSupply.Pending.TaylorVectorDefect
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
/-!
# Large rates on a tail of paths with bounded real background jets

The real estimates of the explicit flag paths depend on the backgrounds only through bounds
on their real jets after `anchor - B`. For paths with the free logarithms of the explicit
paths and real backgrounds with uniformly bounded jets, the Taylor extensions of the real
backgrounds in the imaginary direction are controlled backgrounds on every range, so the real
induction applies, and far out every rate exceeds any given bound on the whole range after
`anchor - B`.

Source: `02-flags.tex:366–407,429–487,540–553`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths

variable {m k : ℕ} {F : FlagSignature m k}

theorem ofReal_comp_contDiff {ρ : ℝ → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => (ρ t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hρ

/-- The Taylor extension of a real reference with bounded real jets is a controlled
background with zero Taylor error on any open domain. -/
def taylorBackground (N : ℕ) (D : Set ℂ) (hD : IsOpen D) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (Cst : ℝ) (hC : 0 < Cst)
    (hjet : ∀ a : ℕ, a ≤ N + 1 → ∀ u : ℝ,
      (∃ v : ℝ, (u : ℂ) + Complex.I * v ∈ D) →
      ‖realJet a (fun t => (ρ t : ℂ)) u‖ ≤ Cst) : ControlledBackground N where
  domain := D
  domain_open := hD
  reference := fun t => (ρ t : ℂ)
  value := fun z => realTaylor N (fun t => (ρ t : ℂ)) z.re z.im
  smooth := ((contDiff_realTaylor_extension_smooth N (ofReal_comp_contDiff hρ)).of_le (by simp)).contDiffOn
  reference_smooth := (ofReal_comp_contDiff hρ).of_le (by simp)
  constant := Cst
  constant_positive := hC
  comparison := by
    intro a _ u v _
    have e : (fun w : ℝ => realTaylor N (fun t => (ρ t : ℂ)) ((u : ℂ) + Complex.I * w).re
        ((u : ℂ) + Complex.I * w).im) = realTaylor N (fun t => (ρ t : ℂ)) u := by
      funext w; simp
    show ‖realJet a (fun w : ℝ => realTaylor N (fun t => (ρ t : ℂ)) ((u : ℂ) + Complex.I * w).re
        ((u : ℂ) + Complex.I * w).im) v - realJet a (realTaylor N (fun t => (ρ t : ℂ)) u) v‖ ≤ _
    rw [e, sub_self, norm_zero]
    exact mul_nonneg hC.le (pow_nonneg (abs_nonneg v) _)
  real_jet_bound := hjet

/-- The triangular determination of a path with a smooth background vector on an open part
of its domain. -/
def taylorDetermination (P : FreePath F) (D : Set ℂ) (hD : IsOpen D) (hDP : D ⊆ P.domain)
    (β : ℂ → ComplexSpace m) (hβ : ContDiff ℝ (⊤ : ℕ∞) β) : BandDetermination P where
  domain := D
  domain_open := hD
  background := β
  background_smooth := hβ.contDiffOn
  logarithm := fun i z => flagLogVector F (β z) (P.freeLog z) i
  logarithm_smooth := fun i => ((contDiff_flagLogVector F i).of_le le_top).comp_contDiffOn
    (hβ.contDiffOn.prodMk
      (((P.freeLog_analytic.mono hDP).contDiffOn_of_completeSpace).restrict_scalars ℝ))
  free_identity := fun _ _ i => flagLogVector_free F _ _ i
  dependency_identity := fun _ _ _ hi => flagLogVector_dependent F _ _ hi

/-- The Taylor background vector of a path. -/
def taylorVector (N : ℕ) (P : FreePath F) (z : ℂ) : ComplexSpace m :=
  fun l => realTaylor N (fun t => ((P.referenceBackground t l : ℝ) : ℂ)) z.re z.im

theorem referenceBackground_apply_smooth (P : FreePath F) (l : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => P.referenceBackground t l) :=
  (contDiff_apply ℝ ℝ l).comp P.referenceBackground_smooth

theorem taylorVector_smooth (N : ℕ) (P : FreePath F) : ContDiff ℝ (⊤ : ℕ∞) (taylorVector N P) :=
  contDiff_pi.2 fun l => contDiff_realTaylor_extension_smooth N
    (ofReal_comp_contDiff (referenceBackground_apply_smooth P l))

/-- Far out along paths with the free logarithms, anchors and exceptional constants of
explicit flag paths, defined after `anchor - B`, whose real backgrounds have uniformly bounded
jets of order at most two after `anchor - B`, every rate exceeds any given bound on the whole
range after `anchor - B`. Source: `02-flags.tex:366–407,429–487,540–553`. -/
theorem exists_rate_tail {A : FlagSequence F} (hA : Saturated A) {B : ℝ}
    (X : ExplicitFlagPaths A B) (P : ℕ → FreePath F)
    (hfree : ∀ q, (P q).freeLog = (X.path q).freeLog)
    (hanchor : ∀ q, (P q).anchor = (X.path q).anchor)
    (hexc : ∀ q, (P q).uncappedAnchor = (X.path q).uncappedAnchor)
    (hback : ∀ q, (P q).start < (P q).anchor - B)
    (hdom : ∀ q, {z : ℂ | (P q).anchor - B < z.re} ⊆ (P q).domain)
    (Cst : ℝ) (hC : 0 < Cst)
    (hjet : ∀ q (l : Fin m) (r : ℕ), r ≤ 2 → ∀ u : ℝ, (P q).anchor - B < u →
      ‖realJet r (fun t => ((P q).referenceBackground t l : ℂ)) u‖ ≤ Cst) (M : ℝ) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ (j : Fin m) (u : ℝ), (P q).anchor - B < u →
      M ≤ (P q).rate j u := by
  classical
  have hDo : ∀ q, IsOpen {z : ℂ | (P q).anchor - B < z.re} := fun q =>
    isOpen_lt continuous_const Complex.continuous_re
  let V : ControlledPathVariations X 1 :=
    { path := P
      same_free := hfree
      same_anchor := hanchor
      same_exceptional := hexc
      backstep := hback
      first := 0
      width := 4
      width_large := le_rfl
      constant := Cst
      constant_positive := hC
      determination := fun q _ _ => taylorDetermination (P q) _ (hDo q) (hdom q)
        (taylorVector 1 (P q)) (taylorVector_smooth 1 (P q))
      background := fun q _ _ l => taylorBackground 1 _ (hDo q)
        (fun t => (P q).referenceBackground t l) (referenceBackground_apply_smooth (P q) l)
        Cst hC (fun a ha u hu => hjet q l a ha u
          (halfplane_projection_realPart ((P q).anchor - B) u hu))
      path_domain := fun q _ _ _ hz => hdom q hz.1
      domain := fun _ _ _ _ _ hz => hz.1
      background_domain := fun _ _ _ _ _ _ hz => hz.1
      current_background := fun _ _ _ _ _ _ _ => rfl
      real_background := fun _ _ _ _ _ => rfl
      background_bound := fun _ _ _ _ => le_rfl
      background_defect := fun q _ _ _ l => ⟨Cst, fun z hz =>
        realTaylor_one_defect_le (fun t => (P q).referenceBackground t l)
          (referenceBackground_apply_smooth (P q) l) Cst z (hjet q l 2 le_rfl z.re hz.1)⟩ }
  have hgood := good_all (V := V) (S := 1) hA le_rfl le_rfl
  have hexp : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u ∧
      pathLog V q i u / 2 ≤ deriv (pathLog V q i) u) :=
    Tail.all (fun i => ((hgood i).exp_le.and (hgood i).growth).mono fun _ _ _ h => h)
  have hdiv : Tendsto (startOf V) atTop atTop := by
    refine (tendsto_atTop_add_const_right _ (-B) X.anchors_diverge).congr fun q => ?_
    show (X.path q).anchor + -B = (P q).anchor - B
    rw [hanchor q]; ring
  obtain ⟨q₀, hq₀⟩ := hexp.and (Tail.start_index_ge hdiv (Real.log (2 * |M| + 1)))
  refine ⟨q₀, fun q hq j u hu => ?_⟩
  obtain ⟨hall, hs⟩ := hq₀ q hq u hu
  obtain ⟨h1, h2⟩ := hall j
  have hL : 2 * |M| + 1 ≤ Real.exp (startOf V q) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * |M| + 1)]
    exact Real.exp_le_exp.2 hs
  have hu' : Real.exp (startOf V q) ≤ Real.exp u := Real.exp_le_exp.2 hu.le
  show M ≤ deriv ((P q).referenceLog j) u
  have h2' : pathLog V q j u / 2 ≤ deriv ((P q).referenceLog j) u := h2
  have h1' : Real.exp u ≤ pathLog V q j u := h1
  linarith [le_abs_self M]

end Hilbert16.OneRateLayers.PathSupply
