import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinAfter
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.GoodPhase
/-! # Rejoining a controlled family at one prescribed angle

Move each trial's start beyond its numerical preparations, and rejoin its
predecessor collar at the common prescribed angle. The side and both
polynomial buffer estimates survive the rejoining. The trial inputs and
their representatives still come from the original controlled family.
Source: `02-flags.tex:581–619,636–697`; `03-separation.tex:91–124`;
`04-calculus.tex:46–77,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Rejoin all trials at the same predecessor band. The numerical estimates
used by the geometric construction are required on the forward ranges
before the new cuts. The old reply applies to the resulting angular family. -/
theorem exists_rejoined_trials_from (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (p : Fin m) {ε : ℝ} (ε0 : 0 < ε) (angleSmall : ∀ i, 4 * ε ≤ (A.test i).geometry.epsilon p)
    (s S : ι → ℝ) (start : ∀ i, (A.test i).geometry.commonStart ≤ s i) (cut : ∀ i, s i ≤ S i)
    (closed : ∀ i, s i < S i ∨ p.val + 1 = m ∧ FollowsFreeRules (A.test i).path)
    (error : ∀ i u, s i < u → (A.test i).geometry.error.value u ≤ 1 / 100)
    (fast : ∀ i u, s i < u → 2 ≤ (A.test i).path.rate p u ∧
      4 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (side : ∀ i sign u, s i < u →
      (A.test i).path.rate p u * Real.cos (signedPhase (A.test i).geometry sign p p u (((A.test i).geometry.room sign p).side u)) ≤ ε / 4)
    (bufferSmall : ∀ i sign u, s i < u → ((A.test i).geometry.room sign p).sideWidth u ≤
      ε / (8 * ((A.test i).path.rate p u) ^ 2)) :
    ∃ D : RejoinedTrialData A, D.family.InAngularRooms ∧
      (∀ i sign j, ((D.geometry i).room sign j).side = ((A.test i).geometry.room sign j).side) ∧
      (∀ i, (D.geometry i).error = rejoinedError (A.test i).geometry.error) ∧
      (∀ i sign j, j.val ≠ p.val + 1 →
        ((D.geometry i).room sign j).lower = ((A.test i).geometry.room sign j).lower) ∧
      (∀ i j, j ≠ p → (D.geometry i).epsilon j = (A.test i).geometry.epsilon j ∧
        ∀ sign, ((D.geometry i).room sign j).good = ((A.test i).geometry.room sign j).good ∧
          ((D.geometry i).room sign j).collarWidth = ((A.test i).geometry.room sign j).collarWidth) ∧
      ∀ i, (D.geometry i).commonStart = S i ∧ (D.geometry i).epsilon p = ε ∧
        ∀ sign u, S i < u →
          ((D.geometry i).room sign p).collarWidth u = ε / (4 * ((A.test i).path.rate p u) ^ 2) := by
  let M := max A.commonBound (max 4 (2 * Real.exp 1))
  have larger (i : ι) := (A.geometry_bound i).trans (le_max_left A.commonBound (max 4 (2 * Real.exp 1)))
  have four : 4 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have factor : 2 * Real.exp 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have chooseGeometry (i : ι) := AngularGeometry.exists_rejoin_from (A.test i).geometry p (start i) (cut i) (closed i) ε0
    (angleSmall i) (larger i) four factor (error i) (fast i) (side i) (bufferSmall i)
  choose H data using chooseGeometry
  have shapeStart (i : ι) := (data i).1
  have shapeDet (i : ι) := (data i).2.1
  have shapeWeight (i : ι) := (data i).2.2.1
  have shapePower (i : ι) := (data i).2.2.2.1
  have shapeAngles (i : ι) := (data i).2.2.2.2.1
  have shapeConstant (i : ι) := (data i).2.2.2.2.2.1
  have shapeError (i : ι) := (data i).2.2.2.2.2.2.1
  have shapeJets (i : ι) := (data i).2.2.2.2.2.2.2.1
  have shapeLog (i : ι) := (data i).2.2.2.2.2.2.2.2.1
  have shapeTail (i : ι) := (data i).2.2.2.2.2.2.2.2.2
  have later (i : ι) : (A.test i).workingAnchor ≤ S i + R.backstep := by
    have old := (start i).trans (cut i)
    rw [(A.test i).geometry_backstep] at old
    linarith
  let D : RejoinedTrialData A := {
    geometry := H
    anchor := fun i => S i + R.backstep
    later := later
    start := fun i => (shapeStart i).trans (by ring)
    order := fun i => (shapeJets i).ge
    weight := shapeWeight
    angles := fun i j => by
      rw [shapeAngles i]
      by_cases hj : j = p
      · subst j
        simpa using (show ε ≤ (A.test i).geometry.epsilon p by linarith [angleSmall i]).trans
          ((A.test i).join_epsilon_guard p)
      · simpa [hj] using (A.test i).join_epsilon_guard j
    inside := fun i => (shapeTail i).2.1
    determination := shapeDet
    power := shapePower
    polylog := fun i => (shapeLog i).trans_le (A.polylog_bound i)
    buffer := fun i => (shapeTail i).1
    constant := M
    constant_le := fun i => (shapeConstant i).le
    modulus := rejoinedError A.geometry_error
    errors := fun i u hf => by
      rw [shapeError i]
      exact mul_le_mul_of_nonneg_left (A.geometry_error_bound i u hf) (Real.exp_pos _).le }
  obtain ⟨par, sideBound, oldRooms⟩ := angular
  refine ⟨D, ⟨⟨par.side, fun j => if j = p then ε else par.epsilon j⟩, sideBound, ?_⟩, ?_, shapeError, ?_, ?_, ?_⟩
  · intro i
    let T := A.test i
    let G := T.geometry
    obtain ⟨oldAngle, oldSide, oldBounds, oldBuffer, oldRoot⟩ := oldRooms i
    refine ⟨?_, (shapeWeight i).trans oldSide, ?_, ?_, ?_⟩
    · intro j
      change (H i).epsilon j = _
      rw [shapeAngles i, funext oldAngle]
    · intro sign j u hu
      obtain ⟨sideEq, widthEq, upperEq⟩ := (shapeTail i).2.2.1 sign j
      have uS : S i < u := by rwa [← shapeStart i, ← (H i).common_start sign j]
      have oldStart : (G.room sign j).start < u :=
        (G.common_start sign j).trans_lt ((start i).trans_lt ((cut i).trans_lt uS))
      have old := oldBounds sign j u oldStart
      have M0 : 0 < M := by linarith
      have C0 : 0 < G.constant := G.constant_positive
      have ratio := (div_pos C0 M0).le
      change ((H i).room sign j).upper u ≤ ((H i).room sign j).side u + 2 * ((H i).room sign j).sideWidth u ∧
        ((H i).room sign j).sideWidth u ≤
          2 / ((H i).constant * T.path.rate j u * (1 + T.path.referenceLog j u) ^ (H i).bufferPower)
      rw [upperEq, sideEq, widthEq, shapeConstant i, (shapeTail i).1]
      refine ⟨?_, ?_⟩
      · have h := mul_le_mul_of_nonneg_left (by linarith [old.1] :
          (G.room sign j).upper u - (G.room sign j).side u ≤ 2 * (G.room sign j).sideWidth u) ratio
        linarith only [h, show 2 * (G.constant / M * (G.room sign j).sideWidth u) =
          G.constant / M * (2 * (G.room sign j).sideWidth u) by ring]
      · have rate0 := G.rates_positive sign j u oldStart
        have ref : 0 < 1 + T.path.referenceLog j u := by linarith [G.reference_positive sign j j u oldStart]
        calc
          _ ≤ (G.constant / M) * (2 / (G.constant * T.path.rate j u * (1 + T.path.referenceLog j u) ^ G.bufferPower)) :=
            mul_le_mul_of_nonneg_left old.2 ratio
          _ = _ := by
            change (G.constant / M) * (2 / (G.constant * T.path.rate j u *
              (1 + T.path.referenceLog j u) ^ G.bufferPower)) =
                2 / (M * T.path.rate j u * (1 + T.path.referenceLog j u) ^ G.bufferPower)
            field_simp [C0.ne', M0.ne', rate0.ne', ref.ne']
    · change (H i).sidePower + 2 ≤ (H i).bufferPower
      rw [shapePower i, (shapeTail i).1]
      exact oldBuffer
    · intro sign j root u hu
      change -(1 / T.path.rate j u) ≤ ((H i).room sign j).lower u
      rw [(shapeTail i).2.2.2.1 sign j root]
      apply oldRoot sign j root u
      apply (G.common_start sign j).trans_lt
      have uS : S i < u := by rwa [← shapeStart i, ← (H i).common_start sign j]
      exact (start i).trans_lt ((cut i).trans_lt uS)
  · exact fun i sign j => ((shapeTail i).2.2.1 sign j).1
  · exact fun i => (shapeTail i).2.2.2.2.1
  · intro i j other
    refine ⟨?_, fun sign => (shapeTail i).2.2.2.2.2.1 sign j other⟩
    change (H i).epsilon j = _
    rw [shapeAngles i]
    exact if_neg other
  · intro i
    change (H i).commonStart = S i ∧ (H i).epsilon p = ε ∧ _
    refine ⟨shapeStart i, ?_, fun sign u hu => ((shapeTail i).2.2.2.2.2.2 sign u hu).1⟩
    rw [shapeAngles i]
    simp

/-- Rejoin a family at cuts strictly past the preparation columns. -/
theorem exists_rejoined_trials_at_cuts (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (p : Fin m) {ε : ℝ} (ε0 : 0 < ε) (angleSmall : ∀ i, 4 * ε ≤ (A.test i).geometry.epsilon p)
    (s S : ι → ℝ) (start : ∀ i, (A.test i).geometry.commonStart ≤ s i) (cut : ∀ i, s i < S i)
    (error : ∀ i u, s i < u → (A.test i).geometry.error.value u ≤ 1 / 100)
    (fast : ∀ i u, s i < u → 2 ≤ (A.test i).path.rate p u ∧
      4 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (side : ∀ i sign u, s i < u →
      (A.test i).path.rate p u * Real.cos (signedPhase (A.test i).geometry sign p p u (((A.test i).geometry.room sign p).side u)) ≤ ε / 4)
    (bufferSmall : ∀ i sign u, s i < u → ((A.test i).geometry.room sign p).sideWidth u ≤
      ε / (8 * ((A.test i).path.rate p u) ^ 2)) :
    ∃ D : RejoinedTrialData A, D.family.InAngularRooms ∧
      ∀ i, (D.geometry i).commonStart = S i ∧ (D.geometry i).epsilon p = ε ∧
        ∀ sign u, S i < u →
          ((D.geometry i).room sign p).collarWidth u = ε / (4 * ((A.test i).path.rate p u) ^ 2) := by
  obtain ⟨D, rooms, _, _, _, _, collar⟩ := exists_rejoined_trials_from A angular p ε0 angleSmall s S start
    (fun i => (cut i).le) (fun i => Or.inl (cut i)) error fast side bufferSmall
  exact ⟨D, rooms, collar⟩

#print axioms exists_rejoined_trials_from
#print axioms exists_rejoined_trials_at_cuts

end Hilbert16.CleanRoom
