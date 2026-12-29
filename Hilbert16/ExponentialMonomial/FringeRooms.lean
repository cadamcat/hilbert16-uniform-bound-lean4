import Hilbert16.Blueprint.PacketBounds
import Hilbert16.ExponentialMonomial.RemainderJets
/-!
# Adjacent rooms on an owning fringe

A path point of one band has a common ambient room whose logarithms and
backgrounds are the empty jets of the original evaluation, hence the band
determination. On the owning fringe the next band is available as well, and
the two background values differ by the original fringe estimate.
Source: 04-calculus.tex:141–158,317–329.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One path point of a band has a common room whose logarithm and background
values are the empty jets of the original evaluation.
Source: 04-calculus.tex:141–158,317–329. -/
theorem exists_band_room {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (E : PacketEvaluation C T) (sign : Bool) (band : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain) :
    ∃ room : CurrentRoom C sign band,
      T.input z ∈ room.domain ∧
      room.lift = E.lift sign band ∧
      (∀ i, (C.logarithm sign band i).value (room.logarithm i) (T.input z) =
        (E.logarithm sign band i).jet [] z) ∧
      (∀ i, (C.background sign band i).value (room.background i) (T.input z) =
        (E.background sign band i).jet [] z) := by
  classical
  have hL := fun i : Fin m => (E.logarithm sign band i).locally_represented z hz
  have hB := fun i : Fin m => (E.background sign band i).locally_represented z hz
  choose WL rL _hWL hLz hLtag hLrep using hL
  choose WB rB _hWB hBz hBtag hBrep using hB
  refine ⟨{
    lift := E.lift sign band
    logarithm := rL
    background := rB
    logarithm_lift := fun i => (hLtag i).trans (E.logarithm_lift sign band i)
    background_lift := fun i => (hBtag i).trans (E.background_lift sign band i) },
    ?_, rfl, ?_, ?_⟩
  · rw [CurrentRoom.mem_domain]
    exact ⟨fun i => (hLrep i z ⟨hLz i, hz⟩).1, fun i => (hBrep i z ⟨hBz i, hz⟩).1⟩
  · intro i
    have hjet := (hLrep i z ⟨hLz i, hz⟩).2 []
    simpa [complexIndependentJet] using hjet.symm
  · intro i
    have hjet := (hBrep i z ⟨hBz i, hz⟩).2 []
    simpa [complexIndependentJet] using hjet.symm

/-- A room built from the original jets agrees with the band determination
at that path point. Source: 04-calculus.tex:141–158,317–329. -/
theorem room_matches_determination {Rq : PacketRequest m n k b}
    {T : PacketTest F n b Rq} (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (room : CurrentRoom C sign band) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain)
    (hlog : ∀ i, (C.logarithm sign band i).value (room.logarithm i) (T.input z) =
      (E.logarithm sign band i).jet [] z)
    (hbg : ∀ i, (C.background sign band i).value (room.background i) (T.input z) =
      (E.background sign band i).jet [] z) :
    (∀ i, room.scaleValue i (T.input z) =
      (T.geometry.determination sign band).scale i z) ∧
    (∀ i, (C.background sign band i).value (room.background i) (T.input z) =
      (T.geometry.determination sign band).background z i) := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [CurrentRoom.scaleValue, hlog i, E.logarithm_identity sign band i z hz]
    rfl
  · intro i
    rw [hbg i, E.background_identity sign band i z hz]

/-- Adjacent bands on an owning fringe supply rooms whose scales and
backgrounds are the two determinations, and whose background difference is
the original fringe estimate. Source: 04-calculus.tex:317–329. -/
theorem exists_fringe_adjacent_rooms {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : UniformPacketBounds A E) (idx : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test idx).path z.re) :
    ∃ (room : CurrentRoom C sign j)
      (outer : CurrentRoom C sign ⟨j.val + 1, hj⟩),
      (A.test idx).input z ∈ room.domain ∩ outer.domain ∧
      (∀ i, room.scaleValue i ((A.test idx).input z) =
        ((A.test idx).geometry.determination sign j).scale i z) ∧
      (∀ i, outer.scaleValue i ((A.test idx).input z) =
        ((A.test idx).geometry.determination sign ⟨j.val + 1, hj⟩).scale i z) ∧
      (∀ i, (C.background sign j i).value (room.background i) ((A.test idx).input z) =
        ((A.test idx).geometry.determination sign j).background z i) ∧
      (∀ i,
        (C.background sign ⟨j.val + 1, hj⟩ i).value (outer.background i)
          ((A.test idx).input z) =
        ((A.test idx).geometry.determination sign ⟨j.val + 1, hj⟩).background z i) ∧
      ∀ l, ‖(C.background sign j l).value (room.background l) ((A.test idx).input z) -
          (C.background sign ⟨j.val + 1, hj⟩ l).value (outer.background l)
            ((A.test idx).input z)‖ ≤
        B.constant * Real.exp (-B.fringePrecision *
          (((A.test idx).geometry.determination sign j).scale j z).re) := by
  let T := A.test idx
  let next : Fin m := ⟨j.val + 1, hj⟩
  have hzj : z ∈ (T.geometry.room sign j).domain := by
    have h := hz
    simp only [BandRoom.fringe, mem_ofPred_eq] at h
    exact h.1
  have hzn : z ∈ (T.geometry.room sign next).domain :=
    T.geometry.fringe_overlap sign j hj hz
  obtain ⟨room, hxroom, _, hlog, hbg⟩ := exists_band_room (E idx) sign j hzj
  obtain ⟨outer, hxouter, _, hlogN, hbgN⟩ := exists_band_room (E idx) sign next hzn
  obtain ⟨hscale, hbgD⟩ := room_matches_determination (E idx) sign j room hzj hlog hbg
  obtain ⟨hscaleN, hbgN'⟩ :=
    room_matches_determination (E idx) sign next outer hzn hlogN hbgN
  refine ⟨room, outer, ⟨hxroom, hxouter⟩, hscale, hscaleN, hbgD, hbgN', ?_⟩
  intro l
  have hgap := B.background_fringe idx sign j hj l z hz hready
  rw [(hbg l).symm, (hbgN l).symm] at hgap
  exact hgap

/-- A strictly later node is smaller in the descending node measure. -/
private theorem later_node_smaller {i l : Fin m} (h : i < l) :
    (measure fun t : Fin m => m - t.val).rel l i := by
  show m - l.val < m - i.val
  exact Nat.sub_lt_sub_left i.isLt h

open Classical

/-- Descending bound for a scale gap. A free node contributes nothing. A
dependent node contributes its outer-scale norm times the order-one defect
of the strictly later bounds and one background budget.
Source: 04-calculus.tex:324–329. -/
noncomputable def rateGapBudget {k : ℕ} (F : FlagSignature m k) (M : ℝ)
    (scaleNorm : Fin m → ℝ) : Fin m → ℝ :=
  (measure fun i : Fin m => m - i.val).wf.fix fun i rec =>
    if i ∈ Set.range F.freeNode then 0 else
      let beta : ℝ := (∑ l ∈ Finset.univ.filter (i < ·),
        ‖(F.coefficient i l : ℂ)‖ *
          if h : i < l then rec l (later_node_smaller h) else 0) + M
      scaleNorm i * (beta * Real.exp beta)

theorem rateGapBudget_free {k : ℕ} (F : FlagSignature m k) (M : ℝ)
    (scaleNorm : Fin m → ℝ) {i : Fin m} (hi : i ∈ Set.range F.freeNode) :
    rateGapBudget F M scaleNorm i = 0 := by
  rw [rateGapBudget, WellFounded.fix_eq]
  simp [hi]

theorem rateGapBudget_dependent {k : ℕ} (F : FlagSignature m k) (M : ℝ)
    (scaleNorm : Fin m → ℝ) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    rateGapBudget F M scaleNorm i =
      scaleNorm i * (((∑ l ∈ Finset.univ.filter (i < ·),
        ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) + M) *
        Real.exp ((∑ l ∈ Finset.univ.filter (i < ·),
          ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) + M)) := by
  rw [rateGapBudget, WellFounded.fix_eq]
  simp only [hi, ite_false]
  refine congrArg (fun t => scaleNorm i * (t * Real.exp t)) ?_
  refine congrArg (fun t => t + M) ?_
  apply Finset.sum_congr rfl
  intro l hl
  simp [(Finset.mem_filter.mp hl).2]

theorem rateGapBudget_nonneg {k : ℕ} (F : FlagSignature m k) {M : ℝ}
    (scaleNorm : Fin m → ℝ) (hM : 0 ≤ M) (hS : ∀ i, 0 ≤ scaleNorm i) (i : Fin m) :
    0 ≤ rateGapBudget F M scaleNorm i := by
  apply (measure fun t : Fin m => m - t.val).wf.induction i
  intro i ih
  by_cases hi : i ∈ Set.range F.freeNode
  · rw [rateGapBudget_free F M scaleNorm hi]
  · rw [rateGapBudget_dependent F M scaleNorm hi]
    refine mul_nonneg (hS i) (mul_nonneg ?_ (Real.exp_nonneg _))
    exact add_nonneg
      (Finset.sum_nonneg fun l hl => mul_nonneg (norm_nonneg _)
        (ih l (later_node_smaller (Finset.mem_filter.mp hl).2))) hM

/-- On an owning fringe the current band's scale has nonnegative real part.
Source: 04-calculus.tex:317–329. -/
theorem fringe_diagonal_real_nonneg {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} (idx : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe) :
    0 ≤ (((A.test idx).geometry.determination sign j).scale j z).re := by
  let G := (A.test idx).geometry
  let P := (A.test idx).path
  have hdom : z ∈ (G.room sign j).domain := by
    have h := hz
    simp only [BandRoom.fringe, mem_ofPred_eq] at h
    exact h.1
  have hstart : (G.room sign j).start < z.re := by
    have h := hdom
    simp only [BandRoom.domain, mem_ofPred_eq] at h
    exact h.1
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hji : j ≤ i := le_of_lt (Finset.mem_filter.mp hi).2
    have hbase : 0 < 1 + P.referenceLog i z.re :=
      add_pos zero_lt_one
        (lt_trans zero_lt_one (G.reference_positive sign j i z.re hstart))
    have hret := G.retained_buffer sign j i z hji hdom
    rw [FreePath.scale] at hret
    exact le_trans
      (div_nonneg (Real.exp_pos (P.referenceLog i z.re)).le
        (pow_pos hbase G.bufferPower).le) hret
  have htail : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re :=
    mul_nonneg G.sideWeight_positive.le hsum
  have hpos : 0 ≤ P.scale j z.re /
      (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) := by
    rw [FreePath.scale]
    refine div_nonneg (Real.exp_pos _).le ?_
    exact mul_nonneg G.constant_positive.le
      (le_of_lt (Real.rpow_pos_of_pos
        (lt_trans zero_lt_one (G.reference_positive sign j j z.re hstart))
        (G.sidePower + 1)))
  exact le_trans (add_nonneg htail hpos) (G.side_buffer sign j z hz)

end Hilbert16.ExponentialMonomial
