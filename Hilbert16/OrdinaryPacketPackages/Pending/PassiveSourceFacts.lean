import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveJetFacts
/-! # Source decompositions of the passive extension -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

private theorem passiveUnliftIndex_passiveInputIndex (n q k : ℕ)
    (i : Fin (n + k)) :
    passiveUnliftIndex n q k (passiveInputIndex n q k i) = some i := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [passiveUnliftIndex, passiveInputIndex]
  · intro j
    simp [passiveUnliftIndex, passiveInputIndex]

private theorem passiveInputIndex_eq_of_unliftIndex (n q k : ℕ)
    (j : Fin ((n + q) + k)) (i : Fin (n + k))
    (h : passiveUnliftIndex n q k j = some i) :
    passiveInputIndex n q k i = j := by
  apply Fin.ext
  cases j using Fin.addCases with
  | left jo =>
      cases jo using Fin.addCases with
      | left jo =>
          simp [passiveUnliftIndex] at h
          subst i
          simp [passiveInputIndex]
      | right jp => simp [passiveUnliftIndex] at h
  | right jf =>
      simp [passiveUnliftIndex] at h
      subst i
      simp [passiveInputIndex]

private theorem passiveUnliftWord_liftWord (n q k : ℕ)
    (v : List (ComplexDerivativeSlot (n + k))) :
    passiveUnliftWord n q k (passiveLiftWord n q k v) = some v := by
  induction v with
  | nil => rfl
  | cons s v ih =>
      have ih' : List.mapM
          (fun t : ComplexDerivativeSlot ((n + q) + k) =>
            (passiveUnliftIndex n q k t.1).map fun i => (i, t.2))
          (passiveLiftWord n q k v) = some v := by
        simpa only [passiveUnliftWord, passiveLiftWord] using ih
      change List.mapM
          (fun t : ComplexDerivativeSlot ((n + q) + k) =>
            (passiveUnliftIndex n q k t.1).map fun i => (i, t.2))
          (List.map (passiveLiftSlot n q k) v) = some v at ih'
      change List.mapM
          (fun t : ComplexDerivativeSlot ((n + q) + k) =>
            (passiveUnliftIndex n q k t.1).map fun i => (i, t.2))
          (passiveLiftWord n q k (s :: v)) = some (s :: v)
      rw [passiveLiftWord, List.map_cons, List.mapM_cons]
      simp only [passiveLiftSlot]
      rw [passiveUnliftIndex_passiveInputIndex]
      simp only [Option.map_some, Option.bind_some]
      rw [ih']
      rfl

private theorem passiveUnliftWord_eq_some_iff (n q k : ℕ)
    (w : List (ComplexDerivativeSlot ((n + q) + k)))
    (v : List (ComplexDerivativeSlot (n + k)))
    (h : passiveUnliftWord n q k w = some v) :
    passiveLiftWord n q k v = w := by
  induction w generalizing v with
  | nil =>
      simp only [passiveUnliftWord, List.mapM_nil] at h
      cases v <;> simp [passiveLiftWord] at h ⊢
  | cons s w ih =>
      simp only [passiveUnliftWord, List.mapM_cons] at h
      cases hi : passiveUnliftIndex n q k s.1 with
      | none => simp [hi] at h
      | some i =>
          simp only [hi, Option.map_some, Option.bind_some] at h
          cases hu : passiveUnliftWord n q k w with
          | none =>
              have hu' : List.mapM
                  (fun t : ComplexDerivativeSlot ((n + q) + k) =>
                    (passiveUnliftIndex n q k t.1).map fun i => (i, t.2)) w = none := by
                simpa only [passiveUnliftWord] using hu
              rw [hu'] at h
              simp at h
          | some u =>
              have hu' : List.mapM
                  (fun t : ComplexDerivativeSlot ((n + q) + k) =>
                    (passiveUnliftIndex n q k t.1).map fun i => (i, t.2)) w = some u := by
                simpa only [passiveUnliftWord] using hu
              rw [hu'] at h
              simp at h
              have hv : (i, s.2) :: u = v := h
              subst v
              simp only [passiveLiftWord, List.map_cons, passiveLiftSlot]
              exact congrArg₂ List.cons
                (congrArg (fun x => (x, s.2))
                  (passiveInputIndex_eq_of_unliftIndex n q k s.1 i hi))
                (ih u hu)

private theorem passiveLiftedJet_liftWord (n q k : ℕ)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (v : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    passiveLiftedJet n q k J (passiveLiftWord n q k v) z = J v z := by
  simp [passiveLiftedJet, passiveUnliftWord_liftWord]

private theorem passiveUnliftWord_cons_some (n q k : ℕ)
    (w : List (ComplexDerivativeSlot ((n + q) + k)))
    (v : List (ComplexDerivativeSlot (n + k))) (j : Fin ((n + q) + k)) (t : Bool)
    (i : Fin (n + k))
    (hj : passiveUnliftIndex n q k j = some i)
    (hw : passiveUnliftWord n q k w = some v) :
    passiveUnliftWord n q k ((j, t) :: w) = some ((i, t) :: v) := by
  have hw' : List.mapM
      (fun s : ComplexDerivativeSlot ((n + q) + k) =>
        (passiveUnliftIndex n q k s.1).map fun i => (i, s.2)) w = some v := by
    simpa only [passiveUnliftWord] using hw
  simp only [passiveUnliftWord, List.mapM_cons, hj, Option.map_some]
  simp [hw']

private theorem passiveUnliftWord_cons_none_index (n q k : ℕ)
    (w : List (ComplexDerivativeSlot ((n + q) + k))) (j : Fin ((n + q) + k)) (t : Bool)
    (hj : passiveUnliftIndex n q k j = none) :
    passiveUnliftWord n q k ((j, t) :: w) = none := by
  simp [passiveUnliftWord, List.mapM_cons, hj]

private theorem passiveUnliftWord_cons_none_tail (n q k : ℕ)
    (w : List (ComplexDerivativeSlot ((n + q) + k))) (j : Fin ((n + q) + k)) (t : Bool)
    (hw : passiveUnliftWord n q k w = none) :
    passiveUnliftWord n q k ((j, t) :: w) = none := by
  cases hj : passiveUnliftIndex n q k j with
  | none => simp [passiveUnliftWord, List.mapM_cons, hj]
  | some i =>
      have hw' : List.mapM
          (fun s : ComplexDerivativeSlot ((n + q) + k) =>
            (passiveUnliftIndex n q k s.1).map fun i => (i, s.2)) w = none := by
        simpa only [passiveUnliftWord] using hw
      simp only [passiveUnliftWord, List.mapM_cons, hj, Option.map_some]
      simp [hw']

private def passiveJetDefect (n q k : ℕ)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (w : List (ComplexDerivativeSlot ((n + q) + k)))
    (d : DefectDirection ((n + q) + k)) (z : ℂ) : ℂ :=
  match d with
  | .independent j =>
      passiveLiftedJet n q k J ((j, true) :: w) z -
        Complex.I * passiveLiftedJet n q k J ((j, false) :: w) z
  | .path => fderiv ℝ (passiveLiftedJet n q k J w) z Complex.I -
      Complex.I * fderiv ℝ (passiveLiftedJet n q k J w) z 1

private def passiveOldJetDefect (n k : ℕ)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (w : List (ComplexDerivativeSlot (n + k)))
    (d : DefectDirection (n + k)) (z : ℂ) : ℂ :=
  match d with
  | .independent j => J ((j, true) :: w) z - Complex.I * J ((j, false) :: w) z
  | .path => fderiv ℝ (J w) z Complex.I - Complex.I * fderiv ℝ (J w) z 1

private theorem passiveJetDefect_eq_weight (n q k : ℕ)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (w : List (ComplexDerivativeSlot ((n + q) + k)))
    (d : DefectDirection ((n + q) + k)) (z : ℂ) :
    passiveJetDefect n q k J w d z =
      passiveDefectWeight n q k w d *
        passiveOldJetDefect n k J (passiveOldWord n q k w)
          (passiveOldDirection n q k d) z := by
  by_cases hw : passiveUnliftWord n q k w = none
  · cases d with
    | path =>
        have hjet : passiveLiftedJet n q k J w = 0 := by
          funext x
          simp [passiveLiftedJet, hw]
        simp [passiveJetDefect, passiveLiftedJet, passiveOldJetDefect,
          passiveDefectWeight, passiveOldWord, passiveDirectionLifts, hw, hjet,
          fderiv_const]
    | independent j =>
        have htrue : passiveUnliftWord n q k ((j, true) :: w) = none := by
          cases hj : passiveUnliftIndex n q k j with
          | none => exact passiveUnliftWord_cons_none_index n q k w j true hj
          | some i => exact passiveUnliftWord_cons_none_tail n q k w j true hw
        have hfalse : passiveUnliftWord n q k ((j, false) :: w) = none := by
          cases hj : passiveUnliftIndex n q k j with
          | none => exact passiveUnliftWord_cons_none_index n q k w j false hj
          | some i => exact passiveUnliftWord_cons_none_tail n q k w j false hw
        simp [passiveJetDefect, passiveLiftedJet, passiveOldJetDefect,
          passiveDefectWeight, passiveOldWord, passiveDirectionLifts, hw, htrue, hfalse]
  · cases hu : passiveUnliftWord n q k w with
    | none => exact (hw hu).elim
    | some v =>
        have hword : passiveOldWord n q k w = v := by simp [passiveOldWord, hu]
        cases d with
        | path =>
            have hjet : passiveLiftedJet n q k J w = J v := by
              unfold passiveLiftedJet
              rw [hu]
            unfold passiveJetDefect passiveOldJetDefect
            rw [passiveOldDirection, hjet]
            simp [passiveDefectWeight, passiveDirectionLifts, hu, hword]
        | independent j =>
            cases hj : passiveUnliftIndex n q k j with
            | none =>
                have htrue : passiveUnliftWord n q k ((j, true) :: w) = none :=
                  passiveUnliftWord_cons_none_index n q k w j true hj
                have hfalse : passiveUnliftWord n q k ((j, false) :: w) = none :=
                  passiveUnliftWord_cons_none_index n q k w j false hj
                simp [passiveJetDefect, passiveLiftedJet, passiveOldJetDefect,
                  passiveDefectWeight, passiveDirectionLifts, hu, hword, hj, htrue, hfalse]
            | some i =>
                have htrue := passiveUnliftWord_cons_some n q k w v j true i hj hu
                have hfalse := passiveUnliftWord_cons_some n q k w v j false i hj hu
                simp [passiveJetDefect, passiveLiftedJet, passiveOldJetDefect,
                  passiveDefectWeight, passiveDirectionLifts, passiveOldDirection,
                  hu, hword, hj, htrue, hfalse]

private theorem passiveAtomDomain_eq {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    {r : Space q} {W : PacketRequest m n k b} {U : PacketTest F n b W}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveLift r U R) (E : PacketEvaluation P.core U)
    (a : PacketAtom (passiveCore P q r)) :
    a.domain (L.evaluation E) = (passiveOldAtom a).domain E := by
  cases a <;> rfl

private theorem passiveAtomDefect_eq {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    {r : Space q} {W : PacketRequest m n k b} {U : PacketTest F n b W}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveLift r U R) (E : PacketEvaluation P.core U)
    (a : PacketAtom (passiveCore P q r))
    (w : List (ComplexDerivativeSlot ((n + q) + k)))
    (d : DefectDirection ((n + q) + k)) (z : ℂ) :
    liftedDefect (a.evaluation (L.evaluation E)) w d z =
      passiveJetDefect n q k ((passiveOldAtom a).evaluation E).jet w d z := by
  cases a <;> cases d <;>
    simp [PacketAtom.evaluation, PassiveLift.evaluation, passiveLiftEvaluation,
      passiveLiftLifted, passiveOldAtom, passiveJetDefect, liftedDefect]

private theorem passiveOldAtomDefect_eq {Tag : Type} {m n q k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    {r : Space q} {W : PacketRequest m n k b} {U : PacketTest F n b W}
    (E : PacketEvaluation P.core U) (a : PacketAtom (passiveCore P q r))
    (w : List (ComplexDerivativeSlot (n + k))) (d : DefectDirection (n + k)) (z : ℂ) :
    liftedDefect ((passiveOldAtom a).evaluation E) w d z =
      passiveOldJetDefect n k ((passiveOldAtom a).evaluation E).jet w d z := by
  cases a <;> cases d <;>
    simp [PacketAtom.evaluation, passiveOldAtom, passiveOldJetDefect, liftedDefect]

/-- Requested source objects and words of a working request are old ones; join
indices and cutoff mechanisms are kept; a weighted old source is a source of
the lifted evaluation; a lifted defect is the weight times the old defect of
the old word and direction.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,1089–1144. -/
theorem passiveSourceFacts {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) : PassiveSourceFacts P q r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W R sign j a h
    rcases h with ⟨α, rfl, hα⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hα⟩
    · exact Or.inl ⟨α, rfl, hα⟩
    · exact Or.inr (Or.inl ⟨l, rfl⟩)
    · exact Or.inr (Or.inr ⟨l, α, rfl, hα⟩)
  · intro W ι B R L w hw
    change w ∈ passivePullWords W.derivatives ∪ R.derivatives at hw
    rcases Finset.mem_union.mp hw with hp | hr
    · have hp' : ∃ v ∈ W.derivatives, passiveLiftWord n q k v = w := by
        simpa [passivePullWords] using (Finset.mem_image.mp hp)
      obtain ⟨v, hv, hEq⟩ := hp'
      rw [← hEq]
      simpa [passiveOldWord, passiveUnliftWord_liftWord] using hv
    · cases hu : passiveUnliftWord n q k w with
      | none =>
          have hnil : [] ∈ R.derivatives :=
            R.derivatives_sublist w hr [] (List.nil_sublist w)
          have hLift : passiveLiftWord n q k [] ∈ R.derivatives := by
            simpa [passiveLiftWord] using hnil
          have hnilOld : [] ∈ W.derivatives := L.words_le [] hLift
          simpa [passiveOldWord, hu] using hnilOld
      | some v =>
          have hLift : passiveLiftWord n q k v ∈ R.derivatives := by
            rw [passiveUnliftWord_eq_some_iff n q k w v hu]
            exact hr
          have hv := L.words_le v hLift
          simpa [passiveOldWord, hu] using hv
  · intro w d
    by_cases h : ((passiveUnliftWord n q k w).isSome && passiveDirectionLifts n q k d) = true
    · simp [passiveDefectWeight, h]
    · simp [passiveDefectWeight, h]
  · intro j μ
    cases μ <;> rfl
  · intro j μ c node hr hd hl cos hc h
    cases μ with
    | cutoff c' node' hr' hd' hl' cos' hc' =>
        simp only [passiveMechanism, SourceMechanism.cutoff.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl
    | join i hi => cases h
  · intro W U R L E sign j H S c
    intro z hz
    have hS : S.value z ≠ 0 := right_ne_zero_of_mul hz
    have hregion := S.support hS
    cases hm : S.mechanism with
    | cutoff rule node hnode hdep hchild cos hcos =>
        rw [hm] at hregion
        change z ∈ E.cutoffDomain rule ∧
          ∃ slot, (E.cutoff rule).jet [slot] z ≠ 0 at hregion
        simp only [passiveMechanism, SourceMechanism.region, PassiveLift.evaluation,
          passiveLiftEvaluation, passiveLiftLifted]
        rcases hregion with ⟨hdom, slot, hjet⟩
        refine ⟨hdom, passiveLiftSlot n q k slot, ?_⟩
        change passiveLiftedJet n q k (E.cutoff rule).jet
          (passiveLiftWord n q k [slot]) z ≠ 0
        rw [passiveLiftedJet_liftWord]
        exact hjet
    | join i hi =>
        rw [hm] at hregion
        change z ∈ (U.geometry.room sign i).collar at hregion
        simp only [passiveMechanism, SourceMechanism.region, PassiveLift.test,
          passiveExtendTest]
        exact hregion
  · intro W U R L E sign j H S c z hz hready hc
    have hS : S.value z ≠ 0 := right_ne_zero_of_mul hc
    have hbaseline : (passiveMechanism r S.mechanism).baseline sign L.test z =
        S.mechanism.baseline sign U z := by
      cases S.mechanism with
      | cutoff rule node hnode hdep hchild cos hcos => cases cos <;> rfl
      | join i hi => rfl
    rw [hbaseline]
    exact S.cost_comparison z hz hready hS
  · intro W U E sign j H S c z hz hready hc
    exact S.cost_positive z hz hready (right_ne_zero_of_mul hc)
  · intro W U E sign j H S c hc z hz hready
    rw [norm_mul]
    calc
      ‖c‖ * ‖S.value z‖ ≤ 1 * ‖S.value z‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = ‖S.value z‖ := one_mul _
      _ ≤ S.prefactor * Real.exp (-S.precision * S.cost z) := S.estimate z hz hready
  · intro W U R L E sign j H a hdomain
    rw [passiveAtomDomain_eq L E a]
    exact (passive_sourceRegion_subset L a).trans hdomain
  · intro W U R L E sign j a w d H S z hz
    rw [passiveAtomDefect_eq L E a w d z]
    rw [passiveJetDefect_eq_weight]
    have hsum := S.exact_sum z (passive_sourceRegion_subset L a hz)
    rw [passiveOldAtomDefect_eq E a (passiveOldWord n q k w)
      (passiveOldDirection n q k d) z] at hsum
    rw [hsum, Finset.mul_sum]

end Hilbert16.OrdinaryPacketPackages
