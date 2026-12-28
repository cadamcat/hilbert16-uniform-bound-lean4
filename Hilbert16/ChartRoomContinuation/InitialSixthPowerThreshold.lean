import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialOuterThreshold
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-! # A common threshold for the sixth-power upper edge -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison

/-- The original comparison expressions supply a reference floor and
a log-gap floor along with the numerical bounds for the sixth-power room.
Source `02-flags.tex:602–619,659–697`, `03-separation.tex:91–112`,
and `04-calculus.tex:795–812`. -/
theorem initialSixthPowerThreshold_exists_of_floors
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (first : Fin m) (C M referenceFloor gapFloor : ℝ)
    (constant : 0 < C) :
    ∃ threshold : RateThreshold m, familyGate A threshold ∧
      ∀ a u, (A.test a).workingAnchor ≤ u → threshold.Ready (A.test a).path u →
        (A.test a).geometry.error.value u ≤ 1 / 100 ∧
        ∀ j, let f := (A.test a).path.referenceLog j u
          max 10 referenceFloor ≤ f ∧ C * M ≤ 1 + f ∧ C * (1 + f) ^ 6 ≤ Real.exp f ∧
            ∀ i, j < i → gapFloor ≤ f - (A.test a).path.referenceLog i u := by
  obtain ⟨outer, outerGate, outerBounds⟩ := initialOuterThreshold_exists A first C
  let floor := max (max 10 referenceFloor) (C * M)
  let logs : List (RateExpression m × ℝ) :=
    (Finset.univ : Finset (Fin m)).toList.map fun j => (.logarithm j, floor)
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  let gap (p : Fin m × Fin m) : RateExpression m :=
    .add (.logarithm p.1) (.mul (.constant (-1)) (.logarithm p.2))
  let gaps := pairs.toList.map fun p => (gap p, gapFloor)
  let threshold : RateThreshold m := ⟨outer.comparisons ++ (logs ++ gaps)⟩
  refine ⟨threshold, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with outerMember | newMember
    · exact outerGate e outerMember
    rcases List.mem_append.mp newMember with logMember | gapMember
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp logMember
      obtain ⟨entry, includes, shape⟩ := A.logarithm_comparisons j
      exact ⟨entry, includes, shape.symm⟩
    · obtain ⟨⟨j, i⟩, member, rfl⟩ := List.mem_map.mp gapMember
      have order : j < i := (Finset.mem_filter.mp (Finset.mem_toList.mp member)).2
      obtain ⟨entry, includes, shape⟩ := A.gap_comparisons j i order
      exact ⟨entry, includes, shape.symm⟩
  · intro a u anchor ready
    have outerReady : outer.Ready (A.test a).path u :=
      fun e he => ready e (List.mem_append_left _ he)
    obtain ⟨error, expBound⟩ := outerBounds a u anchor outerReady
    refine ⟨error, fun j => ?_⟩
    let f := (A.test a).path.referenceLog j u
    have hlog : (RateExpression.logarithm j, floor) ∈ logs :=
      List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    have hfloor : floor ≤ f :=
      ready _ (List.mem_append_right _ (List.mem_append_left _ hlog))
    have fLarge : max 10 referenceFloor ≤ f := (le_max_left _ _).trans hfloor
    have fTen : 10 ≤ f := (le_max_left _ _).trans fLarge
    have sep : C * M ≤ f := (le_max_right _ _).trans hfloor
    have base : 1 ≤ 1 + f := by linarith only [fTen]
    have sixth : C * (1 + f) ^ 6 ≤ Real.exp f := by
      calc
        _ ≤ C * (1 + f) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base (by norm_num)) constant.le
        _ ≤ 2 * C * (1 + f) ^ 8 :=
          mul_le_mul_of_nonneg_right (by linarith only [constant]) (by positivity)
        _ ≤ _ := expBound j
    refine ⟨fLarge, by linarith only [sep], sixth, ?_⟩
    intro i order
    have hpair : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, order⟩
    have hgap : (gap (j, i), gapFloor) ∈ gaps :=
      List.mem_map.mpr ⟨(j, i), Finset.mem_toList.mpr hpair, rfl⟩
    have numerical := ready _ (List.mem_append_right _ (List.mem_append_right _ hgap))
    change gapFloor ≤ f + (-1) * (A.test a).path.referenceLog i u at numerical
    linarith only [numerical]

/-- The original comparison expressions can demand all the column bounds
used to retain samples above an original side of buffer exponent at least seven.
Source `02-flags.tex:602–619,659–697`, `03-separation.tex:91–112`,
and `04-calculus.tex:795–812`. -/
theorem initialSixthPowerThreshold_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (first : Fin m) (C M : ℝ) (constant : 0 < C) :
    ∃ threshold : RateThreshold m, familyGate A threshold ∧
      ∀ a u, (A.test a).workingAnchor ≤ u → threshold.Ready (A.test a).path u →
        (A.test a).geometry.error.value u ≤ 1 / 100 ∧
        ∀ j, let f := (A.test a).path.referenceLog j u
          10 ≤ f ∧ C * M ≤ 1 + f ∧ C * (1 + f) ^ 6 ≤ Real.exp f ∧
            ∀ i, j ≤ i → (A.test a).path.referenceLog i u ≤ f := by
  obtain ⟨threshold, gate, bounds⟩ :=
    initialSixthPowerThreshold_exists_of_floors A first C M 10 0 constant
  refine ⟨threshold, gate, fun a u anchor ready => ?_⟩
  obtain ⟨error, column⟩ := bounds a u anchor ready
  refine ⟨error, fun j => ?_⟩
  obtain ⟨reference, sep, expBound, gaps⟩ := column j
  refine ⟨(le_max_left _ _).trans reference, sep, expBound, fun i order => ?_⟩
  rcases order.eq_or_lt with same | strict
  · subst i
    exact le_rfl
  · exact sub_nonneg.mp (gaps i strict)

#print axioms initialSixthPowerThreshold_exists_of_floors
#print axioms initialSixthPowerThreshold_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
