import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallBasic
/-!
# The shift step of a small slot term is one class step
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The class list of the shift step of a small slot term is equivalent to one class step at the rates
`(χ, ω N - σω)` (`χ` and `σω` only with the charge argument) when the term has `D`-power `N` and `X`- and `λ`-powers adding
up to `P`, or vanishes on `O`; the new terms keep this property. Source: `08-mixed.tex:691–705,1130–1135`. -/
theorem smallSlotStep_classes_equiv (ω χ σω : ℝ) (charge : Bool) (N P : ℕ) (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O) (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers)
    (hs : AnalyticOnNhd ℂ s.1 O)
    (hN : (s.2.shift = N ∧ s.2.clock + s.2.lead = P) ∨ ∀ pt ∈ O, s.1 pt = 0) :
    (∀ s' ∈ smallSlotStep ω χ σω charge d s, AnalyticOnNhd ℂ s'.1 O ∧
        ((s'.2.shift = N ∧ s'.2.clock + s'.2.lead = P) ∨ ∀ pt ∈ O, s'.1 pt = 0)) ∧
      ClockClassEquiv O (smallSlotClassList (smallSlotStep ω χ σω charge d s))
        (clockClassStep (if charge then χ else 0, ω * (N : ℝ) - (if charge then σω else 0)) d
          (s.1, smallSlotPowersClass s.2)) := by
  obtain ⟨f, α⟩ := s
  obtain ⟨sh, clk, ld, iW, ra, iL⟩ := α
  dsimp only at hs hN ⊢
  have hzero : (∀ pt ∈ O, f pt = 0) → ∀ pt ∈ O, fderiv ℂ f pt d.2 = 0 := by
    intro h pt hpt
    have hev : f =ᶠ[nhds pt] fun _ => (0 : ℂ) := Filter.eventually_of_mem (hO.mem_nhds hpt) h
    rw [hev.fderiv_eq]
    simp
  have hanD : AnalyticOnNhd ℂ (fun pt => fderiv ℂ f pt d.2) O := by
    have happ : AnalyticOnNhd ℂ (fun L : MixedCoefficientPoint S →L[ℂ] ℂ => L d.2) Set.univ :=
      fun L _ => (ContinuousLinearMap.apply ℂ ℂ d.2).analyticAt L
    exact happ.comp hs.fderiv (Set.mapsTo_univ _ _)
  have hc : ∀ c : ℂ, AnalyticOnNhd ℂ (fun pt => c * f pt) O :=
    fun c => AnalyticOnNhd.mul analyticOnNhd_const hs
  constructor
  · intro s' hs'
    simp only [smallSlotStep, List.mem_cons] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h7
    · exact ⟨hanD, hN.imp id fun h pt hpt => hzero h pt hpt⟩
    · exact ⟨hc _, hN.imp id fun h pt hpt => by simp [h pt hpt]⟩
    · refine ⟨hc _, ?_⟩
      rcases Nat.eq_zero_or_pos clk with hl | hl
      · exact Or.inr fun pt _ => by simp [hl]
      · rcases hN with ⟨h1, h2⟩ | h
        · exact Or.inl ⟨h1, by dsimp only; omega⟩
        · exact Or.inr fun pt hpt => by simp [h pt hpt]
    · exact ⟨hc _, hN.imp id fun h pt hpt => by simp [h pt hpt]⟩
    · exact ⟨hc _, hN.imp id fun h pt hpt => by simp [h pt hpt]⟩
    · exact ⟨hc _, hN.imp id fun h pt hpt => by simp [h pt hpt]⟩
    · exact ⟨hc _, hN.imp id fun h pt hpt => by simp [h pt hpt]⟩
    · cases h7
  · unfold ClockClassEquiv
    rcases hN with ⟨hsh, -⟩ | h
    · subst hsh
      intro κ' pt _
      obtain ⟨p, q⟩ := κ'
      simp only [clockClassSum, smallSlotClassList, smallSlotStep, clockClassStep,
        smallSlotPowersClass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Prod.mk.injEq]
      rcases Nat.eq_zero_or_pos clk with hl | hl
      · subst hl
        split_ifs <;> first | omega | (push_cast; ring)
      · obtain ⟨m, rfl⟩ : ∃ m, clk = m + 1 := ⟨clk - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        split_ifs <;> first | omega | (push_cast; ring)
    · intro κ' pt hpt
      simp [clockClassSum, smallSlotClassList, smallSlotStep, clockClassStep, h pt hpt,
        hzero h pt hpt]

end Hilbert16.MixedLayers
