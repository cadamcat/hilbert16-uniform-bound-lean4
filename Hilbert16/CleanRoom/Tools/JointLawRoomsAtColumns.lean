import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ColumnTaylorClose
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Tools.JointLawRoomComparison
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.InnerBarrierAngle
/-! # The rooms of a family in the rooms of other tests on its paths

A family in the angular rooms of a finite request has common join angles, one side weight and thin rooms. Another test
runs over the free path of a member, with the same real backgrounds at one column up to a finite order. Its geometry has
larger join angles, a smaller side weight, a larger side power, a smaller buffer power and a bounded constant. Beyond one
common threshold of the family every room of the member at this column lies in the room of the other test.
Source: `02-flags.tex:352–364,581–634,659–697,735–774`; `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:46–77,663–694,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Two controlled backgrounds with the same real jets at a column up to an order are close there to the next power of the
height, whatever their own orders are. Source: `02-flags.tex:352–364,735–747`; `04-calculus.tex:795–803`. -/
theorem controlledBackgrounds_close {K N order : ℕ} (B : ControlledBackground K) (D : ControlledBackground N) {u v c : ℝ}
    (hK : order ≤ K) (hN : order ≤ N) (unit : |v| ≤ 1) (inB : (u : ℂ) + Complex.I * v ∈ B.domain)
    (inD : (u : ℂ) + Complex.I * v ∈ D.domain) (same : ∀ e ≤ order, realJet e B.reference u = realJet e D.reference u)
    (boundB : B.constant ≤ c) (boundD : D.constant ≤ c) :
    ‖B.value ((u : ℂ) + Complex.I * v) - D.value ((u : ℂ) + Complex.I * v)‖ ≤
      ((K : ℝ) + N + 2) * c * |v| ^ (order + 1) := by
  have none (C : ℝ) (f : ℝ → ℂ) : ∀ e, order < e → e ≤ order → ‖realJet e f u‖ ≤ C := fun e lo hi => absurd hi (by omega)
  have first := Hilbert16.CleanRoom.ControlledBackground.close_of_jets B (g := B.reference) (N := order) (order := order) (v := v) le_rfl hK unit le_rfl inB
    (fun _ _ => rfl) (none 0 _)
  have second := Hilbert16.CleanRoom.ControlledBackground.close_of_jets D (g := B.reference) (N := order) (order := order) (v := v) le_rfl hN unit le_rfl inD same
    (none 0 _)
  have cPos : 0 < c := B.constant_positive.trans_le boundB
  have power : 0 ≤ |v| ^ (order + 1) := pow_nonneg (abs_nonneg _) _
  have size {M : ℕ} (E : ControlledBackground M) (bound : E.constant ≤ c) :
      (((order - order : ℕ) : ℝ) + ((M - order : ℕ) : ℝ)) * max 0 E.constant + E.constant ≤ ((M : ℝ) + 1) * c := by
    rw [Nat.sub_self, Nat.cast_zero, zero_add, max_eq_right E.constant_positive.le]
    have le : ((M - order : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M order
    have := mul_le_mul le bound E.constant_positive.le (Nat.cast_nonneg M)
    linarith
  have split : B.value ((u : ℂ) + Complex.I * v) - D.value ((u : ℂ) + Complex.I * v) =
      (realTaylor order B.reference u v - D.value ((u : ℂ) + Complex.I * v)) -
        (realTaylor order B.reference u v - B.value ((u : ℂ) + Complex.I * v)) := by ring
  rw [split]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ((N : ℝ) + 1) * c * |v| ^ (order + 1) + ((K : ℝ) + 1) * c * |v| ^ (order + 1) :=
      add_le_add (second.trans (mul_le_mul_of_nonneg_right (size D boundD) power))
        (first.trans (mul_le_mul_of_nonneg_right (size B boundB) power))
    _ = _ := by ring

/-- The constant of an angular geometry is at least four, by its two bounds of the good collar.
Source: `02-flags.tex:585–590`. -/
theorem angularConstant_ge_four {P : FreePath F} (G : AngularGeometry P) (j : Fin m) : 4 ≤ G.constant := by
  have started : (G.room true j).start < G.commonStart + 1 := by rw [G.common_start]; linarith
  have rate := G.rates_positive true j _ started
  have low := G.collar_width_lower true j _ started
  have high := G.collar_width_quarter true j _ started
  have both := low.trans high
  have eps := G.epsilon_positive j
  have square : 0 < P.rate j (G.commonStart + 1) ^ 2 := by positivity
  rw [div_le_div_iff₀ (mul_pos G.constant_positive square) (by positivity)] at both
  have : G.epsilon j * P.rate j (G.commonStart + 1) ^ 2 * 4 ≤ G.epsilon j * P.rate j (G.commonStart + 1) ^ 2 * G.constant := by
    linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- A geometry on the free path of a member, at a column where both have started: the same reference data, larger join
angles, a smaller side weight, a larger side power, and bounded constants.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:91–112,191–205`. -/
structure WiderGeometryAt (T : PacketTest F n b R) {Q : FreePath F} (G : AngularGeometry Q) (u c e : ℝ) (B : ℕ) : Prop where
  free_log : Q.freeLog = T.path.freeLog
  started : G.commonStart < u
  error : G.error.value u ≤ 1 / 100
  reference : ∀ j, Q.referenceLog j u = T.path.referenceLog j u
  rate : ∀ j, Q.rate j u = T.path.rate j u
  constant : G.constant ≤ c
  buffer : G.bufferPower ≤ B
  weight : G.sideWeight ≤ T.geometry.sideWeight
  power : T.geometry.sidePower ≤ G.sidePower
  joins : ∀ j, 2 * T.geometry.epsilon j ≤ G.epsilon j ∧ G.epsilon j ≤ e
  first_lower : ∀ sign (j : Fin m), j.val = 0 → (G.room sign j).lower u ≤ (T.geometry.room sign j).lower u

set_option maxHeartbeats 800000 in
/-- Beyond one common threshold of a family in the angular rooms, the rooms of each member at a column lie in those of
every wider geometry on its path whose backgrounds are close there.
Source: `02-flags.tex:581–634,659–697,735–774`; `03-separation.tex:91–112,142–147,191–205`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_roomsInWider (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms) {B : ℕ}
    (buffers : ∀ i, B + 1 ≤ (A.test i).geometry.bufferPower) {L c e : ℝ} (hL : 0 ≤ L) (hc : 0 < c) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, (A.test i).geometry.commonStart < u → H.Ready (A.test i).path u →
      ∀ {Q : FreePath F} (G : AngularGeometry Q), WiderGeometryAt (A.test i) G u c e B → ∀ sign,
        (∀ (j l : Fin m) (v : ℝ), j ≤ l → |v| ≤ 1 → atHeight sign u v ∈ ((A.test i).geometry.room sign j).domain →
          atHeight sign u v ∈ (G.room sign j).domain →
          ‖(G.determination sign j).background (atHeight sign u v) l -
            ((A.test i).geometry.determination sign j).background (atHeight sign u v) l‖ ≤ L * |v| ^ (B + 3)) →
        ∀ (j : Fin m) (v : ℝ), atHeight sign u v ∈ ((A.test i).geometry.room sign j).domain →
          atHeight sign u v ∈ (G.room sign j).domain := by
  classical
  obtain ⟨p, -, inRooms⟩ := angular
  rcases isEmpty_or_nonempty ι with empty | ⟨⟨i₀⟩⟩
  · exact ⟨⟨[]⟩, fun _ used => (List.not_mem_nil used).elim, fun i => isEmptyElim i⟩
  have angles (j : Fin m) : 0 < p.epsilon j := (inRooms i₀).1 j ▸ (A.test i₀).geometry.epsilon_positive j
  have sidePos : 0 < p.side := (inRooms i₀).2.1 ▸ (A.test i₀).geometry.sideWeight_positive
  obtain ⟨eps, epsPos, epsLe⟩ : ∃ eps : ℝ, 0 < eps ∧ ∀ j, eps ≤ p.epsilon j := by
    haveI : Nonempty (Fin m) := ⟨(A.test i₀).path.smallestNode⟩
    obtain ⟨j₀, least⟩ := Finite.exists_min p.epsilon
    exact ⟨p.epsilon j₀, angles j₀, least⟩
  let factor : ℝ := (6 + p.side * m) * (40 * c)
  have factorPos : 0 < factor := by positivity
  let small : ℝ := min (eps / 2) (1 / factor)
  have smallPos : 0 < small := lt_min (by positivity) (by positivity)
  choose H₁ common₁ own using fun j : Fin m =>
    controlledFamily_logPerturbation_of_order A j B 1 hL smallPos
  obtain ⟨x₀, grows⟩ := eventually_atTop.mp (Hilbert16.Separation.eventually_mul_one_add_pow_le_exp c B)
  let gapFactor : ℝ := 32 * p.side * (m + 1)
  have gapPos : 0 < gapFactor := by positivity
  let floor : ℝ := max (max x₀ (Real.exp 12 + 1)) (max (max (2 * c) (2 * e)) (max (1 + Real.log gapFactor) A.commonBound))
  obtain ⟨H₀, common₀, late⟩ := controlledFamily_lateFloors A floor (show (0 : ℝ) < 1 / 100 by norm_num)
  let Hs : RateThreshold m := ⟨(List.finRange m).flatMap fun j => (H₁ j).comparisons⟩
  refine ⟨⟨H₀.comparisons ++ Hs.comparisons⟩, common₀.append (CommonFar.flat _ H₁ fun j _ => common₁ j), ?_⟩
  intro i u started ready Q G wider sign backgrounds j v inside
  obtain ⟨ready₀, readyS⟩ := (RateThreshold.ready_append H₀ Hs).mp ready
  let O := (A.test i).geometry
  let P := (A.test i).path
  have startO (s : Bool) (l : Fin m) : (O.room s l).start < u := by rw [O.common_start]; exact started
  have cut : (A.test i).workingAnchor - R.backstep < u := by
    have := (A.test i).geometry_backstep
    linarith
  obtain ⟨familyError, large, gaps⟩ := late i u (O.path_start.trans_lt started) ready₀
  have err : O.error.value u ≤ 1 / 100 := (A.geometry_error_bound i u cut.le).trans familyError
  have floors : x₀ ≤ floor ∧ Real.exp 12 + 1 ≤ floor ∧ 2 * c ≤ floor ∧ 2 * e ≤ floor ∧ 1 + Real.log gapFactor ≤ floor ∧
      A.commonBound ≤ floor :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨floorX, floorE, floorC, floorA, floorG, floorW⟩ := floors
  have thirteen : 13 ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
  have logs (l : Fin m) : floor ≤ P.referenceLog l u := (large l).1
  have rates (l : Fin m) : floor ≤ P.rate l u := (large l).2
  have ratePos (l : Fin m) : 0 < P.rate l u := by linarith [rates l]
  have rateOne (l : Fin m) : 1 ≤ P.rate l u := by linarith [rates l]
  have powOne (l : Fin m) (N : ℕ) : 1 ≤ (1 + P.referenceLog l u) ^ N := one_le_pow₀ (by linarith [logs l])
  have weight : G.sideWeight ≤ p.side := wider.weight.trans_eq (inRooms i).2.1
  let δ : Fin m → ℝ := fun l => small / ((1 + P.referenceLog l u) ^ B * P.rate l u)
  have δNonneg (l : Fin m) : 0 ≤ δ l :=
    div_nonneg smallPos.le (mul_nonneg (zero_le_one.trans (powOne l B)) (ratePos l).le)
  have δRate (l : Fin m) : δ l ≤ small / P.rate l u :=
    div_le_div_of_nonneg_left smallPos.le (ratePos l) (le_mul_of_one_le_left (ratePos l).le (powOne l B))
  have unit (l : Fin m) {y : ℝ} (hy : atHeight sign u y ∈ (O.room sign l).domain) : |y| ≤ 1 := by
    have width := O.angular_width sign l _ hy
    rw [ec_atHeight_re, abs_im_atHeight] at width
    refine width.trans ((div_le_one (ratePos l)).mpr ?_)
    exact (A.geometry_bound i).trans (floorW.trans (rates l))
  have compared : CloseRoomsAt O G sign u δ := by
    refine ⟨started, wider.started, err, wider.error, wider.rate, wider.reference, δNonneg, ?_, ?_, ?_, ?_, wider.weight,
      wider.power, fun l => floorE.trans (logs l), ?_, ?_, ?_, ?_, wider.first_lower sign⟩
    · intro l r y lr here there
      have h := own l i sign (atHeight sign u y) here
        (by rw [ec_atHeight_re]; exact RateThreshold.ready_flat _ H₁ readyS (List.mem_finRange l)) Q (G.determination sign l)
        (G.domain_inside sign l there) (by rw [wider.free_log])
        (fun s ls => by rw [abs_im_atHeight]; exact backgrounds l s y ls (unit l here) here there) r lr
      rw [ec_atHeight_re, pow_one] at h
      exact h
    · intro l
      exact (wider.joins l).1
    · intro l
      rw [div_le_iff₀ (ratePos l)]
      have := (wider.joins l).2
      linarith [rates l]
    · intro l
      have eq : O.epsilon l = p.epsilon l := (inRooms i).1 l
      rw [show O.epsilon l / (2 * (A.test i).path.rate l u) = (O.epsilon l / 2) / P.rate l u by rw [div_div]]
      refine (δRate l).trans (div_le_div_of_nonneg_right ?_ (ratePos l).le)
      have := (min_le_left (eps / 2) (1 / factor)).trans (show eps / 2 ≤ O.epsilon l / 2 by rw [eq]; linarith [epsLe l])
      exact this
    · intro l r lr
      have h := gaps l r lr
      have expo : gapFactor * Real.exp (P.referenceLog r u + 1) ≤ Real.exp (P.referenceLog l u) := by
        rw [← Real.exp_log gapPos, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        change floor ≤ P.referenceLog l u - P.referenceLog r u at h
        linarith
      refine le_trans ?_ expo
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    · intro l
      have base : 0 < (1 + P.referenceLog l u) ^ B := zero_lt_one.trans_le (powOne l B)
      have powers : (1 + P.referenceLog l u) ^ G.bufferPower ≤ (1 + P.referenceLog l u) ^ B :=
        pow_le_pow_right₀ (by linarith [logs l]) wider.buffer
      have first : 6 + G.sideWeight * m ≤ 6 + p.side * m := by
        have := mul_le_mul_of_nonneg_right weight (Nat.cast_nonneg (α := ℝ) m)
        linarith
      have second : 40 * (G.constant * (1 + P.referenceLog l u) ^ G.bufferPower) ≤ 40 * c * (1 + P.referenceLog l u) ^ B := by
        have := mul_le_mul wider.constant powers (pow_nonneg (by linarith [logs l]) _) hc.le
        linarith
      have gNonneg : 0 ≤ G.constant * (1 + P.referenceLog l u) ^ G.bufferPower :=
        mul_nonneg G.constant_positive.le (pow_nonneg (by linarith [logs l]) _)
      have weightNonneg : 0 ≤ 6 + G.sideWeight * m := by
        have := G.sideWeight_positive
        positivity
      calc
        δ l * (6 + G.sideWeight * m) * (40 * (G.constant * (1 + P.referenceLog l u) ^ G.bufferPower)) ≤
            δ l * (6 + p.side * m) * (40 * c * (1 + P.referenceLog l u) ^ B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left first (δNonneg l)) second (by positivity)
            (mul_nonneg (δNonneg l) (weightNonneg.trans first))
        _ = small * factor / P.rate l u := by
          dsimp only [δ, factor]
          have := (ratePos l).ne'
          field_simp
        _ ≤ 1 / P.rate l u := by
          apply div_le_div_of_nonneg_right _ (ratePos l).le
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) factorPos.le).trans_eq (one_div_mul_cancel factorPos.ne')
        _ ≤ 1 := (div_le_one (ratePos l)).mpr (rateOne l)
    · intro l
      have powers : (1 + P.referenceLog l u) ^ G.bufferPower ≤ (1 + P.referenceLog l u) ^ B :=
        pow_le_pow_right₀ (by linarith [logs l]) wider.buffer
      exact (mul_le_mul wider.constant powers (pow_nonneg (by linarith [logs l]) _) hc.le).trans
        (grows _ (floorX.trans (logs l)))
    · intro l
      obtain ⟨top, width⟩ := (inRooms i).2.2.1 sign l u (startO sign l)
      refine top.trans (add_le_add_right ?_ _)
      have four := angularConstant_ge_four O l
      have y0 : 0 < 1 + P.referenceLog l u := by linarith [logs l]
      have y1 : 1 ≤ 1 + P.referenceLog l u := by linarith [logs l]
      have oldPower : (1 + P.referenceLog l u) ^ (B + 1) ≤ (1 + P.referenceLog l u) ^ O.bufferPower :=
        pow_le_pow_right₀ y1 (buffers i)
      have newPower : (1 + P.referenceLog l u) ^ G.bufferPower ≤ (1 + P.referenceLog l u) ^ B :=
        pow_le_pow_right₀ y1 wider.buffer
      have baseB : 0 < (1 + P.referenceLog l u) ^ B := pow_pos y0 _
      have r0 := ratePos l
      have twice : 2 * (O.room sign l).sideWidth u ≤ 4 / (O.constant * P.rate l u * (1 + P.referenceLog l u) ^ O.bufferPower) := by
        have := mul_le_mul_of_nonneg_left width (show (0 : ℝ) ≤ 2 by norm_num)
        refine this.trans_eq ?_
        rw [← mul_div_assoc]
        norm_num
        rfl
      refine twice.trans ?_
      have denominator : 4 * (2 * (G.constant * (1 + P.referenceLog l u) ^ G.bufferPower) * P.rate l u) ≤
          O.constant * P.rate l u * (1 + P.referenceLog l u) ^ O.bufferPower := by
        have a : G.constant * (1 + P.referenceLog l u) ^ G.bufferPower ≤ c * (1 + P.referenceLog l u) ^ B :=
          mul_le_mul wider.constant newPower (pow_nonneg y0.le _) hc.le
        have b' : 2 * (c * (1 + P.referenceLog l u) ^ B) ≤ (1 + P.referenceLog l u) ^ (B + 1) := by
          rw [pow_succ]
          have := mul_le_mul_of_nonneg_left (show 2 * c ≤ 1 + P.referenceLog l u by linarith [logs l]) baseB.le
          linarith
        have c' : 2 * (G.constant * (1 + P.referenceLog l u) ^ G.bufferPower) ≤ (1 + P.referenceLog l u) ^ O.bufferPower := by
          linarith
        have d := mul_le_mul_of_nonneg_right c' r0.le
        have e' : 4 * (P.rate l u * (1 + P.referenceLog l u) ^ O.bufferPower) ≤
            O.constant * (P.rate l u * (1 + P.referenceLog l u) ^ O.bufferPower) :=
          mul_le_mul_of_nonneg_right four (by positivity)
        linarith
      have gPos : 0 < 2 * (G.constant * (1 + P.referenceLog l u) ^ G.bufferPower) * P.rate l u :=
        mul_pos (mul_pos two_pos (mul_pos G.constant_positive (pow_pos y0 _))) r0
      have oPos : 0 < O.constant * P.rate l u * (1 + P.referenceLog l u) ^ O.bufferPower :=
        mul_pos (mul_pos O.constant_positive r0) (pow_pos y0 _)
      change 4 / _ ≤ 1 / (2 * (G.constant * (1 + P.referenceLog l u) ^ G.bufferPower) * P.rate l u)
      rw [div_le_div_iff₀ oPos gPos]
      linarith
  exact compared.room_subset j inside

#print axioms controlledBackgrounds_close
#print axioms angularConstant_ge_four
#print axioms controlledFamily_roomsInWider

end Hilbert16.CleanRoom.JointGrowth
