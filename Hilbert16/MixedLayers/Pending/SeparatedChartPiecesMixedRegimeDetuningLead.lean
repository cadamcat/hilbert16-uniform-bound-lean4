import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.SeparatedFlagFactsMixedSepExponentPositive
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. Non-proportional (`hprop`: `decide (c_W = ratio • c_L) = false`), so `c_H := c_W - ratio • c_L ≠ 0`; it vanishes
below the common leading node `i` (`mixedRegime_clock_lead`) and at `i` (`ratio = leadValue c_W / leadValue c_L`), so its leading
node `i'` satisfies `i < i'` and `leadValue c_H ≠ 0` (`leadIndex`, `leadValue`, `mixedDetuningNode`, `mixedDetuningLeadCoeff`). -/

private theorem leadIndex_eq_of_first_nonzero {m : ℕ} (c : Space m) (i : Fin m)
    (hzero : ∀ j, j < i → c j = 0) (hne : c i ≠ 0) : leadIndex c = i := by
  classical
  let s := Finset.univ.filter fun j : Fin m => c j ≠ 0
  have hi : i ∈ s := by simp [s, hne]
  have hs : s.Nonempty := ⟨i, hi⟩
  have hmin : s.min' hs = i := by
    apply le_antisymm
    · exact Finset.min'_le s i hi
    · by_contra h
      have hjlt : s.min' hs < i := lt_of_not_ge h
      exact (Finset.mem_filter.mp (Finset.min'_mem s hs)).2 (hzero _ hjlt)
  unfold leadIndex
  change s.min = (i : WithTop (Fin m))
  rw [← Finset.coe_min' hs, hmin]

private theorem leadValue_eq_of_leadIndex {m : ℕ} (c : Space m) (i : Fin m)
    (h : leadIndex c = i) : leadValue c = c i := by
  cases hidx : leadIndex c with
  | top => simp [hidx] at h
  | coe j =>
    have hji : j = i := by simpa [hidx] using h
    subst i
    unfold leadValue
    rw [hidx]
    change Option.elim (some j) 0 c = c j
    rfl

theorem mixedRegime_detuning_lead {reg : MixedRegime} (hreg : reg.order = .eq) (hprop : reg.proportional = false)
    {A : PrimitiveFlagMap (.mixed S C) D} (hA : mixedRegime A = reg) :
    mixedLeadNode A < mixedDetuningNode A reg.ratio ∧ mixedDetuningLeadCoeff A reg.ratio ≠ 0 := by
  classical
  let cL := clockCoefficients (A.clockExpression 0)
  let cW := clockCoefficients (A.clockExpression 1)
  let cH := mixedDetuningCoeff A reg.ratio
  let i := mixedLeadNode A
  have hclock : A.clockExpression 0 = .primary (mixed_first_clock_primary A).choose :=
    (mixed_first_clock_primary A).choose_spec
  have hclockCoeffs : cL = (mixedPrimary A).coefficient := by
    funext j
    change clockCoefficients (A.clockExpression 0) j = (mixedPrimary A).coefficient j
    rw [hclock]
    rfl
  have hclockCoeffL : clockCoefficient (A.clockExpression 0) = cL := rfl
  have hclockCoeffW : clockCoefficient (A.clockExpression 1) = cW := rfl
  have hzeroL : ∀ j, j < i → cL j = 0 := by
    intro j hj
    rw [hclockCoeffs]
    exact (mixedPrimary A).positive_leading.choose_spec.2 j (by simpa [i, mixedLeadNode] using hj)
  have hleadCoeff : cL i = mixedLeadCoeff A := by
    simpa [i, mixedLeadCoeff] using congrFun hclockCoeffs (mixedLeadNode A)
  have hLne : cL i ≠ 0 := ne_of_gt (by rw [hleadCoeff]; exact mixedLeadCoeff_pos A)
  have hLindex : leadIndex cL = i := leadIndex_eq_of_first_nonzero cL i hzeroL hLne
  have hWindex : leadIndex cW = i := by
    have hcompare : compare (leadIndex cL) (leadIndex cW) = .eq := by
      have h := hreg
      rw [← hA] at h
      change compare (leadIndex cL) (leadIndex cW) = .eq at h
      exact h
    have hEq : leadIndex cL = leadIndex cW := compare_eq_iff_eq.mp hcompare
    rw [← hEq]
    exact hLindex
  have hzeroW : ∀ j, j < i → cW j = 0 := by
    intro j hj
    by_contra hjne
    have hjmem : j ∈ Finset.univ.filter fun l : Fin m => cW l ≠ 0 := by simp [hjne]
    have hle : leadIndex cW ≤ (j : WithTop (Fin m)) := by
      unfold leadIndex
      exact Finset.min_le hjmem
    rw [hWindex] at hle
    exact (not_le_of_gt hj) (WithTop.coe_le_coe.mp hle)
  have hLvalue : leadValue cL = cL i := leadValue_eq_of_leadIndex cL i hLindex
  have hWvalue : leadValue cW = cW i := leadValue_eq_of_leadIndex cW i hWindex
  have hlead0 : reg.leading 0 = cL i := by
    have h := congrArg (fun r : MixedRegime => r.leading 0) hA
    change leadValue (clockCoefficient (A.clockExpression 0)) = reg.leading 0 at h
    calc
      reg.leading 0 = leadValue (clockCoefficient (A.clockExpression 0)) := h.symm
      _ = cL i := by rw [hclockCoeffL, hLvalue]
  have hlead1 : reg.leading 1 = cW i := by
    have h := congrArg (fun r : MixedRegime => r.leading 1) hA
    change leadValue (clockCoefficient (A.clockExpression 1)) = reg.leading 1 at h
    calc
      reg.leading 1 = leadValue (clockCoefficient (A.clockExpression 1)) := h.symm
      _ = cW i := by rw [hclockCoeffW, hWvalue]
  have hratio : reg.ratio = cW i / cL i := by
    change reg.leading 1 / reg.leading 0 = cW i / cL i
    rw [hlead1, hlead0]
  have hnotprop : cW ≠ reg.ratio • cL := by
    have hdec : decide (clockCoefficient (A.clockExpression 1) =
        (leadValue (clockCoefficient (A.clockExpression 1)) /
          leadValue (clockCoefficient (A.clockExpression 0))) •
            clockCoefficient (A.clockExpression 0)) = false := by
      have h := hprop
      rw [← hA] at h
      change decide (clockCoefficient (A.clockExpression 1) =
        (leadValue (clockCoefficient (A.clockExpression 1)) /
          leadValue (clockCoefficient (A.clockExpression 0))) •
            clockCoefficient (A.clockExpression 0)) = false at h
      exact h
    have hnotprop' := of_decide_eq_false hdec
    intro heq
    apply hnotprop'
    rw [hclockCoeffW, hclockCoeffL, hWvalue, hLvalue, ← hratio]
    exact heq
  have hHne : cH ≠ 0 := by
    intro hz
    apply hnotprop
    exact sub_eq_zero.mp hz
  have hHzero : ∀ j, j < i → cH j = 0 := by
    intro j hj
    change cW j - reg.ratio * cL j = 0
    rw [hzeroW j hj, hzeroL j hj]
    simp
  have hHi : cH i = 0 := by
    change cW i - reg.ratio * cL i = 0
    rw [hratio, div_mul_cancel₀ _ hLne]
    exact sub_self _
  have hHexists : ∃ j, cH j ≠ 0 := by
    by_contra hn
    apply hHne
    funext j
    by_contra hj
    exact hn ⟨j, hj⟩
  let s := Finset.univ.filter fun j : Fin m => cH j ≠ 0
  have hs : s.Nonempty := by
    rcases hHexists with ⟨j, hj⟩
    exact ⟨j, by simp [s, hj]⟩
  let j := s.min' hs
  have hjmem : cH j ≠ 0 := by
    exact (Finset.mem_filter.mp (show j ∈ s from Finset.min'_mem s hs)).2
  have hji : i < j := by
    rcases lt_or_ge i j with hij | hji
    · exact hij
    have hjzero : cH j = 0 := by
      rcases lt_or_eq_of_le hji with hjlt | hjeq
      · exact hHzero j hjlt
      · simpa [hjeq] using hHi
    exact (hjmem hjzero).elim
  have hHindex : leadIndex cH = (j : WithTop (Fin m)) := by
    unfold leadIndex
    change s.min = (j : WithTop (Fin m))
    rw [← Finset.coe_min' hs]
  have hnode : mixedDetuningNode A reg.ratio = j := by
    unfold mixedDetuningNode
    rw [hHindex]
    rfl
  have hvalue : mixedDetuningLeadCoeff A reg.ratio = cH j := by
    exact leadValue_eq_of_leadIndex cH j hHindex
  constructor
  · simpa [i, hnode] using hji
  · rw [hvalue]
    exact hjmem

end Hilbert16.MixedLayers
