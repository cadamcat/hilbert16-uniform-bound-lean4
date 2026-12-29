import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagCalculus.AffineSourceJets
/-! # Vanishing defects of actual holomorphic coordinate sources -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A genuinely holomorphic path source has zero real anti-CR defect. -/
theorem analyticPathSourceDefect_zero {f : ℂ → ℂ} {z : ℂ} (analytic : AnalyticAt ℂ f z) :
    fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = 0 := by
  have realDerivative := analytic.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [realDerivative.fderiv]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  apply sub_eq_zero.mpr
  simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)

/-- Every independent derivative of a coordinate has zero independent
anti-CR defect, including the original coordinate. -/
theorem coordinate_independent_defect_zero {d : ℕ} (i₀ : Fin d)
    (word : List (ComplexDerivativeSlot d)) (j : Fin d) (x : ComplexSpace d) :
    inputDefect j (complexIndependentJet word (fun y : ComplexSpace d => y i₀)) x = 0 := by
  by_cases empty : word = []
  · subst word
    let L := (ContinuousLinearMap.proj i₀ : ComplexSpace d →L[ℂ] ℂ).restrictScalars ℝ
    change fderiv ℝ L x (Pi.single j Complex.I) - Complex.I * fderiv ℝ L x (Pi.single j 1) = 0
    rw [L.fderiv]
    change (Pi.single j Complex.I : ComplexSpace d) i₀ -
      Complex.I * (Pi.single j (1 : ℂ) : ComplexSpace d) i₀ = 0
    classical
    by_cases h : j = i₀
    · subst i₀
      simp
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  · obtain ⟨v, hv, _⟩ := coordinate_nonempty_jet i₀ word empty
    unfold inputDefect
    rw [hv]
    simp [complexIndependentJet, fderiv_const_apply]

/-- A source defect proved zero has the actual empty source decomposition.
All supported-term conditions are then vacuous, without adding a source
term or a numerical approximation. Source: 03-separation.tex:174–205. -/
def sourceDecompositionOfZero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (a : PacketAtom C) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (domain : (T.geometry.room sign j).domain ⊆ a.domain E)
    (zero : ∀ z ∈ (T.geometry.room sign j).domain, liftedDefect (a.evaluation E) word direction z = 0) :
    SourceDecomposition E sign j a word direction H where
  count := 0
  source := Fin.elim0
  atom_domain := fun _ hz => domain hz.1.1.1
  exact_sum := by intro z hz; simpa using zero z hz.1.1.1
  root_count := fun _ => rfl

end Hilbert16.Blueprint
