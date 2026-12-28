import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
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

/-- A free scale is the same independent coordinate in both fringe rooms.
Source: 04-calculus.tex:315–317. -/
theorem fringe_free_rate_gap {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : UniformPacketBounds A E) (idx : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) (l : Fin k) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test idx).path z.re) :
    ∃ (room : CurrentRoom C sign j)
      (outer : CurrentRoom C sign ⟨j.val + 1, hj⟩),
      (A.test idx).input z ∈ room.domain ∩ outer.domain ∧
      room.scaleValue (F.freeNode l) ((A.test idx).input z) -
        outer.scaleValue (F.freeNode l) ((A.test idx).input z) = 0 := by
  obtain ⟨room, outer, hx, _, _, _, _, _⟩ :=
    exists_fringe_adjacent_rooms B idx sign j hj hz hready
  exact ⟨room, outer, hx, room.free_rate_difference outer l _ hx⟩

/-- At a last dependent node the fringe scale gap is the outer scale times
the order-one defect of the original background estimate.
Source: 04-calculus.tex:317–329. -/
theorem fringe_last_rate_gap {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : UniformPacketBounds A E) (idx : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (hmax : ∀ l : Fin m, ¬ i < l) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test idx).path z.re) :
    ∃ (room : CurrentRoom C sign j)
      (outer : CurrentRoom C sign ⟨j.val + 1, hj⟩),
      (A.test idx).input z ∈ room.domain ∩ outer.domain ∧
      ‖room.scaleValue i ((A.test idx).input z) -
          outer.scaleValue i ((A.test idx).input z)‖ ≤
        ‖outer.scaleValue i ((A.test idx).input z)‖ *
          ((B.constant * Real.exp (-B.fringePrecision *
              (((A.test idx).geometry.determination sign j).scale j z).re)) *
            Real.exp (B.constant * Real.exp (-B.fringePrecision *
              (((A.test idx).geometry.determination sign j).scale j z).re))) := by
  obtain ⟨room, outer, hx, _, _, _, _, hbg⟩ :=
    exists_fringe_adjacent_rooms B idx sign j hj hz hready
  refine ⟨room, outer, hx, ?_⟩
  refine le_trans (rate_difference_maximal room outer i hi hmax hx) ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact mul_exp_mono (norm_nonneg _) (hbg i)

/-- One pair of fringe rooms has vanishing free scale gaps, and each dependent
gap is the outer scale times the order-one defect of the strictly later gaps
plus the fringe background estimate. Source: 04-calculus.tex:315–329. -/
theorem fringe_rate_gaps {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : UniformPacketBounds A E) (idx : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test idx).path z.re) :
    ∃ (room : CurrentRoom C sign j)
      (outer : CurrentRoom C sign ⟨j.val + 1, hj⟩),
      (A.test idx).input z ∈ room.domain ∩ outer.domain ∧
      (∀ l : Fin k, room.scaleValue (F.freeNode l) ((A.test idx).input z) -
        outer.scaleValue (F.freeNode l) ((A.test idx).input z) = 0) ∧
      ∀ i, i ∉ Set.range F.freeNode →
        ‖room.scaleValue i ((A.test idx).input z) -
            outer.scaleValue i ((A.test idx).input z)‖ ≤
          ‖outer.scaleValue i ((A.test idx).input z)‖ *
            ((∑ l ∈ Finset.univ.filter (i < ·),
                ‖(F.coefficient i l : ℂ)‖ *
                  ‖room.scaleValue l ((A.test idx).input z) -
                    outer.scaleValue l ((A.test idx).input z)‖ +
              B.constant * Real.exp (-B.fringePrecision *
                (((A.test idx).geometry.determination sign j).scale j z).re)) *
              Real.exp (∑ l ∈ Finset.univ.filter (i < ·),
                ‖(F.coefficient i l : ℂ)‖ *
                  ‖room.scaleValue l ((A.test idx).input z) -
                    outer.scaleValue l ((A.test idx).input z)‖ +
              B.constant * Real.exp (-B.fringePrecision *
                (((A.test idx).geometry.determination sign j).scale j z).re))) := by
  obtain ⟨room, outer, hx, _, _, _, _, hbg⟩ :=
    exists_fringe_adjacent_rooms B idx sign j hj hz hready
  refine ⟨room, outer, hx, fun l => room.free_rate_difference outer l _ hx, ?_⟩
  intro i hi
  refine le_trans (rate_difference_step room outer i hi hx) ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine mul_exp_mono ?_ ?_
  · exact add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
  · exact add_le_add_right (hbg i) _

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

/-- On a final segment of nodes, increasing the scale norms increases the
descending budget. Source: 04-calculus.tex:324–329. -/
theorem rateGapBudget_mono {k : ℕ} (F : FlagSignature m k) {M : ℝ}
    (scaleNorm scaleNorm' : Fin m → ℝ) (hM : 0 ≤ M)
    (hS : ∀ i, 0 ≤ scaleNorm i) (hS' : ∀ i, 0 ≤ scaleNorm' i) (p : Fin m)
    (hst : ∀ i, p ≤ i → scaleNorm i ≤ scaleNorm' i) (i : Fin m) (hi : p ≤ i) :
    rateGapBudget F M scaleNorm i ≤ rateGapBudget F M scaleNorm' i := by
  suffices ∀ i, p ≤ i → rateGapBudget F M scaleNorm i ≤ rateGapBudget F M scaleNorm' i from
    this i hi
  intro i
  apply (measure fun t : Fin m => m - t.val).wf.induction i
  intro i ih hi
  by_cases hfree : i ∈ Set.range F.freeNode
  · rw [rateGapBudget_free F M scaleNorm hfree, rateGapBudget_free F M scaleNorm' hfree]
  · rw [rateGapBudget_dependent F M scaleNorm hfree,
      rateGapBudget_dependent F M scaleNorm' hfree]
    let beta : ℝ := (∑ l ∈ Finset.univ.filter (i < ·),
      ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) + M
    let beta' : ℝ := (∑ l ∈ Finset.univ.filter (i < ·),
      ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm' l) + M
    have hbeta : beta ≤ beta' := by
      refine add_le_add ?_ le_rfl
      apply Finset.sum_le_sum
      intro l hl
      have hlt : i < l := (Finset.mem_filter.mp hl).2
      exact mul_le_mul_of_nonneg_left
        (ih l (later_node_smaller hlt) (hi.trans (le_of_lt hlt))) (norm_nonneg _)
    have hbeta0 : 0 ≤ beta := by
      refine add_nonneg ?_ hM
      apply Finset.sum_nonneg
      intro l hl
      exact mul_nonneg (norm_nonneg _)
        (rateGapBudget_nonneg F scaleNorm hM hS l)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_exp_mono hbeta0 hbeta) (hS' i))
    exact mul_le_mul_of_nonneg_right (hst i hi)
      (mul_nonneg hbeta0 (Real.exp_nonneg _))

/-- Every fringe scale gap is at most the descending budget built from the
outer scale norms and the fringe background estimate.
Source: 04-calculus.tex:324–329. -/
theorem fringe_rate_gap_bound {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : UniformPacketBounds A E) (idx : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test idx).path z.re) :
    ∃ (room : CurrentRoom C sign j)
      (outer : CurrentRoom C sign ⟨j.val + 1, hj⟩),
      (A.test idx).input z ∈ room.domain ∩ outer.domain ∧
      ∀ i, ‖room.scaleValue i ((A.test idx).input z) -
          outer.scaleValue i ((A.test idx).input z)‖ ≤
        rateGapBudget F
          (B.constant * Real.exp (-B.fringePrecision *
            (((A.test idx).geometry.determination sign j).scale j z).re))
          (fun l => ‖outer.scaleValue l ((A.test idx).input z)‖) i := by
  obtain ⟨room, outer, hx, hfree, hstep⟩ :=
    fringe_rate_gaps B idx sign j hj hz hready
  refine ⟨room, outer, hx, ?_⟩
  set M : ℝ := B.constant * Real.exp (-B.fringePrecision *
    (((A.test idx).geometry.determination sign j).scale j z).re)
  have hM : 0 ≤ M := mul_nonneg B.constant_positive.le (Real.exp_pos _).le
  intro i
  apply (measure fun t : Fin m => m - t.val).wf.induction i
  intro i ih
  by_cases hi : i ∈ Set.range F.freeNode
  · obtain ⟨t, rfl⟩ := hi
    rw [hfree t, norm_zero, rateGapBudget_free F M _ ⟨t, rfl⟩]
  · rw [rateGapBudget_dependent F M _ hi]
    have hlater : (∑ l ∈ Finset.univ.filter (i < ·),
        ‖(F.coefficient i l : ℂ)‖ *
          ‖room.scaleValue l ((A.test idx).input z) -
            outer.scaleValue l ((A.test idx).input z)‖) ≤
        ∑ l ∈ Finset.univ.filter (i < ·),
          ‖(F.coefficient i l : ℂ)‖ *
            rateGapBudget F M (fun l => ‖outer.scaleValue l ((A.test idx).input z)‖) l := by
      apply Finset.sum_le_sum
      intro l hl
      exact mul_le_mul_of_nonneg_left
        (ih l (later_node_smaller (Finset.mem_filter.mp hl).2)) (norm_nonneg _)
    refine le_trans (hstep i hi) ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_exp_mono
      (add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM)
      (add_le_add hlater le_rfl)

/-- At or after the next band, the outer scale's modulus is the path's
reference logarithm plus the vanishing angular error.
Source: 04-calculus.tex:317–329. -/
theorem fringe_outer_scale_norm {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : UniformPacketBounds A E) (idx : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) (i : Fin m) (hi : (⟨j.val + 1, hj⟩ : Fin m) ≤ i) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test idx).path z.re) :
    ∃ (room : CurrentRoom C sign j)
      (outer : CurrentRoom C sign ⟨j.val + 1, hj⟩),
      (A.test idx).input z ∈ room.domain ∩ outer.domain ∧
      ‖outer.scaleValue i ((A.test idx).input z)‖ ≤
        Real.exp ((A.test idx).path.referenceLog i z.re +
          (A.test idx).geometry.error.value z.re) := by
  obtain ⟨room, outer, hx, _, hscale, _, _, _⟩ :=
    exists_fringe_adjacent_rooms B idx sign j hj hz hready
  refine ⟨room, outer, hx, ?_⟩
  rw [hscale i, BandDetermination.scale, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hzn : z ∈ ((A.test idx).geometry.room sign ⟨j.val + 1, hj⟩).domain :=
    (A.test idx).geometry.fringe_overlap sign j hj hz
  exact (sub_le_iff_le_add').mp
    ((abs_le.mp ((A.test idx).geometry.angular_real sign ⟨j.val + 1, hj⟩ i z hi hzn)).2)

/-- A last dependent node at or after the next band has a fringe scale gap at
most the reference-logarithm modulus times the order-one defect of the
background estimate. Source: 04-calculus.tex:317–329. -/
theorem fringe_last_rate_reference {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : UniformPacketBounds A E) (idx : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (hmax : ∀ l : Fin m, ¬ i < l) (hlater : (⟨j.val + 1, hj⟩ : Fin m) ≤ i) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test idx).path z.re) :
    ∃ (room : CurrentRoom C sign j)
      (outer : CurrentRoom C sign ⟨j.val + 1, hj⟩),
      (A.test idx).input z ∈ room.domain ∩ outer.domain ∧
      ‖room.scaleValue i ((A.test idx).input z) -
          outer.scaleValue i ((A.test idx).input z)‖ ≤
        Real.exp ((A.test idx).path.referenceLog i z.re +
            (A.test idx).geometry.error.value z.re) *
          ((B.constant * Real.exp (-B.fringePrecision *
              (((A.test idx).geometry.determination sign j).scale j z).re)) *
            Real.exp (B.constant * Real.exp (-B.fringePrecision *
              (((A.test idx).geometry.determination sign j).scale j z).re))) := by
  obtain ⟨room, outer, hx, _, hscale, _, _, hbg⟩ :=
    exists_fringe_adjacent_rooms B idx sign j hj hz hready
  refine ⟨room, outer, hx, ?_⟩
  refine le_trans (rate_difference_maximal room outer i hi hmax hx) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_exp_mono (norm_nonneg _) (hbg i))
    (norm_nonneg _)) ?_
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · rw [hscale i, BandDetermination.scale, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hzn : z ∈ ((A.test idx).geometry.room sign ⟨j.val + 1, hj⟩).domain :=
      (A.test idx).geometry.fringe_overlap sign j hj hz
    exact (sub_le_iff_le_add').mp
      ((abs_le.mp ((A.test idx).geometry.angular_real sign ⟨j.val + 1, hj⟩ i z hlater hzn)).2)
  · exact mul_nonneg (mul_nonneg B.constant_positive.le (Real.exp_pos _).le) (Real.exp_pos _).le

/-- From the next band on, every fringe scale gap is at most the descending
budget whose scale factors are the reference-logarithm moduli.
Source: 04-calculus.tex:324–329. -/
theorem fringe_rate_gap_reference {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : UniformPacketBounds A E) (idx : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test idx).path z.re) :
    ∃ (room : CurrentRoom C sign j)
      (outer : CurrentRoom C sign ⟨j.val + 1, hj⟩),
      (A.test idx).input z ∈ room.domain ∩ outer.domain ∧
      ∀ i, (⟨j.val + 1, hj⟩ : Fin m) ≤ i →
        ‖room.scaleValue i ((A.test idx).input z) -
            outer.scaleValue i ((A.test idx).input z)‖ ≤
          rateGapBudget F
            (B.constant * Real.exp (-B.fringePrecision *
              (((A.test idx).geometry.determination sign j).scale j z).re))
            (fun l => Real.exp ((A.test idx).path.referenceLog l z.re +
              (A.test idx).geometry.error.value z.re)) i := by
  obtain ⟨room, outer, hx, _, hscale, _, _, hbg⟩ :=
    exists_fringe_adjacent_rooms B idx sign j hj hz hready
  refine ⟨room, outer, hx, ?_⟩
  set M : ℝ := B.constant * Real.exp (-B.fringePrecision *
    (((A.test idx).geometry.determination sign j).scale j z).re)
  have hM : 0 ≤ M := mul_nonneg B.constant_positive.le (Real.exp_pos _).le
  let next : Fin m := ⟨j.val + 1, hj⟩
  let reference : Fin m → ℝ := fun l =>
    Real.exp ((A.test idx).path.referenceLog l z.re + (A.test idx).geometry.error.value z.re)
  intro i hi
  have hgap : ‖room.scaleValue i ((A.test idx).input z) -
      outer.scaleValue i ((A.test idx).input z)‖ ≤
      rateGapBudget F M (fun l => ‖outer.scaleValue l ((A.test idx).input z)‖) i := by
    suffices ∀ i, ‖room.scaleValue i ((A.test idx).input z) -
        outer.scaleValue i ((A.test idx).input z)‖ ≤
        rateGapBudget F M (fun l => ‖outer.scaleValue l ((A.test idx).input z)‖) i from this i
    intro i
    apply (measure fun t : Fin m => m - t.val).wf.induction i
    intro i ih
    by_cases hfree : i ∈ Set.range F.freeNode
    · obtain ⟨t, rfl⟩ := hfree
      rw [room.free_rate_difference outer t _ hx, norm_zero,
        rateGapBudget_free F M _ ⟨t, rfl⟩]
    · rw [rateGapBudget_dependent F M _ hfree]
      have hlater : (∑ l ∈ Finset.univ.filter (i < ·),
          ‖(F.coefficient i l : ℂ)‖ *
            ‖room.scaleValue l ((A.test idx).input z) -
              outer.scaleValue l ((A.test idx).input z)‖) ≤
          ∑ l ∈ Finset.univ.filter (i < ·),
            ‖(F.coefficient i l : ℂ)‖ *
              rateGapBudget F M (fun l => ‖outer.scaleValue l ((A.test idx).input z)‖) l := by
        apply Finset.sum_le_sum
        intro l hl
        exact mul_le_mul_of_nonneg_left
          (ih l (later_node_smaller (Finset.mem_filter.mp hl).2)) (norm_nonneg _)
      refine le_trans (rate_difference_step room outer i hfree hx) ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine mul_exp_mono ?_ (add_le_add hlater (hbg i))
      exact add_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
  refine le_trans hgap ?_
  apply rateGapBudget_mono F (fun l => ‖outer.scaleValue l ((A.test idx).input z)‖)
    reference hM (fun _ => norm_nonneg _) (fun _ => Real.exp_nonneg _) next ?_ i hi
  intro l hl
  rw [hscale l, BandDetermination.scale, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hzn : z ∈ ((A.test idx).geometry.room sign next).domain :=
    (A.test idx).geometry.fringe_overlap sign j hj hz
  exact (sub_le_iff_le_add').mp
    ((abs_le.mp ((A.test idx).geometry.angular_real sign next l z hl hzn)).2)

/-- Descending majorant for a scale-gap budget. It depends on an upper bound
`K` for the background term and on the scale norms, not on the particular
smaller background term. Source: 04-calculus.tex:324–329. -/
noncomputable def rateGapMajorant {k : ℕ} (F : FlagSignature m k) (K : ℝ)
    (scaleNorm : Fin m → ℝ) : Fin m → ℝ :=
  (measure fun i : Fin m => m - i.val).wf.fix fun i rec =>
    if i ∈ Set.range F.freeNode then 0 else
      let acc : ℝ := (∑ l ∈ Finset.univ.filter (i < ·),
        ‖(F.coefficient i l : ℂ)‖ * scaleNorm l *
          if h : i < l then rec l (later_node_smaller h) else 0)
      let amplitude : ℝ := 1 + Real.exp K * acc
      amplitude * Real.exp (amplitude * K)

theorem rateGapMajorant_free {k : ℕ} (F : FlagSignature m k) (K : ℝ)
    (scaleNorm : Fin m → ℝ) {i : Fin m} (hi : i ∈ Set.range F.freeNode) :
    rateGapMajorant F K scaleNorm i = 0 := by
  rw [rateGapMajorant, WellFounded.fix_eq]
  simp [hi]

theorem rateGapMajorant_dependent {k : ℕ} (F : FlagSignature m k) (K : ℝ)
    (scaleNorm : Fin m → ℝ) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    rateGapMajorant F K scaleNorm i =
      (1 + Real.exp K * (∑ l ∈ Finset.univ.filter (i < ·),
        ‖(F.coefficient i l : ℂ)‖ * scaleNorm l * rateGapMajorant F K scaleNorm l)) *
        Real.exp ((1 + Real.exp K * (∑ l ∈ Finset.univ.filter (i < ·),
          ‖(F.coefficient i l : ℂ)‖ * scaleNorm l *
            rateGapMajorant F K scaleNorm l)) * K) := by
  rw [rateGapMajorant, WellFounded.fix_eq]
  simp only [hi, ite_false]
  refine congrArg (fun acc =>
    (1 + Real.exp K * acc) * Real.exp ((1 + Real.exp K * acc) * K)) ?_
  apply Finset.sum_congr rfl
  intro l hl
  simp [(Finset.mem_filter.mp hl).2]

theorem rateGapMajorant_nonneg {k : ℕ} (F : FlagSignature m k) (K : ℝ)
    (scaleNorm : Fin m → ℝ) (hS : ∀ i, 0 ≤ scaleNorm i) (i : Fin m) :
    0 ≤ rateGapMajorant F K scaleNorm i := by
  apply (measure fun t : Fin m => m - t.val).wf.induction i
  intro i ih
  by_cases hi : i ∈ Set.range F.freeNode
  · rw [rateGapMajorant_free F K scaleNorm hi]
  · rw [rateGapMajorant_dependent F K scaleNorm hi]
    refine mul_nonneg ?_ (Real.exp_nonneg _)
    refine add_nonneg zero_le_one (mul_nonneg (Real.exp_nonneg _) ?_)
    refine Finset.sum_nonneg fun l hl => ?_
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (hS l))
      (ih l (later_node_smaller (Finset.mem_filter.mp hl).2))

/-- While the background term stays at most `K`, the descending budget is the
scale norm times a `K`-majorant times `M exp M`.
Source: 04-calculus.tex:324–329. -/
theorem rateGapBudget_majorized {k : ℕ} (F : FlagSignature m k) {M K : ℝ}
    (scaleNorm : Fin m → ℝ) (hM : 0 ≤ M) (hK : M ≤ K) (hS : ∀ i, 0 ≤ scaleNorm i)
    (i : Fin m) :
    rateGapBudget F M scaleNorm i ≤
      scaleNorm i * (rateGapMajorant F K scaleNorm i * (M * Real.exp M)) := by
  apply (measure fun t : Fin m => m - t.val).wf.induction i
  intro i ih
  by_cases hi : i ∈ Set.range F.freeNode
  · rw [rateGapBudget_free F M scaleNorm hi, rateGapMajorant_free F K scaleNorm hi]
    exact mul_nonneg (hS i)
      (mul_nonneg (le_refl (0 : ℝ)) (mul_nonneg hM (Real.exp_nonneg _)))
  · rw [rateGapBudget_dependent F M scaleNorm hi]
    have hW := rateGapMajorant_dependent F K scaleNorm hi
    let acc : ℝ := ∑ l ∈ Finset.univ.filter (i < ·),
      ‖(F.coefficient i l : ℂ)‖ * scaleNorm l * rateGapMajorant F K scaleNorm l
    let amplitude : ℝ := 1 + Real.exp K * acc
    set beta : ℝ := (∑ l ∈ Finset.univ.filter (i < ·),
      ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) + M
    have hacc : 0 ≤ acc := by
      refine Finset.sum_nonneg fun l _ => ?_
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (hS l))
        (rateGapMajorant_nonneg F K scaleNorm hS l)
    have hamp : 0 ≤ amplitude :=
      add_nonneg zero_le_one (mul_nonneg (Real.exp_nonneg _) hacc)
    have hbeta0 : 0 ≤ beta := by
      refine add_nonneg ?_ hM
      refine Finset.sum_nonneg fun l _ => ?_
      exact mul_nonneg (norm_nonneg _) (rateGapBudget_nonneg F scaleNorm hM hS l)
    have hlater : (∑ l ∈ Finset.univ.filter (i < ·),
        ‖(F.coefficient i l : ℂ)‖ * rateGapBudget F M scaleNorm l) ≤
        acc * (M * Real.exp M) := by
      refine le_trans (Finset.sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_left
          (ih l (later_node_smaller (Finset.mem_filter.mp hl).2)) (norm_nonneg _)) ?_
      refine le_of_eq ?_
      have hassoc : ∀ l : Fin m,
          ‖(F.coefficient i l : ℂ)‖ *
              (scaleNorm l * (rateGapMajorant F K scaleNorm l * (M * Real.exp M))) =
            (‖(F.coefficient i l : ℂ)‖ * scaleNorm l *
                rateGapMajorant F K scaleNorm l) * (M * Real.exp M) := by
        intro l
        calc
          ‖(F.coefficient i l : ℂ)‖ *
              (scaleNorm l * (rateGapMajorant F K scaleNorm l * (M * Real.exp M))) =
            ‖(F.coefficient i l : ℂ)‖ *
              ((scaleNorm l * rateGapMajorant F K scaleNorm l) * (M * Real.exp M)) := by
              rw [mul_assoc (scaleNorm l) (rateGapMajorant F K scaleNorm l) (M * Real.exp M)]
          _ = (‖(F.coefficient i l : ℂ)‖ *
              (scaleNorm l * rateGapMajorant F K scaleNorm l)) * (M * Real.exp M) := by
              rw [← mul_assoc (‖(F.coefficient i l : ℂ)‖)
                (scaleNorm l * rateGapMajorant F K scaleNorm l) (M * Real.exp M)]
          _ = (‖(F.coefficient i l : ℂ)‖ * scaleNorm l *
              rateGapMajorant F K scaleNorm l) * (M * Real.exp M) := by
              rw [← mul_assoc (‖(F.coefficient i l : ℂ)‖) (scaleNorm l)
                (rateGapMajorant F K scaleNorm l)]
      simp_rw [hassoc]
      rw [← Finset.sum_mul]
    have hbeta : beta ≤ amplitude * M := by
      refine le_trans (add_le_add hlater le_rfl) ?_
      have hshift : acc * (M * Real.exp M) + M = (acc * Real.exp M + 1) * M := by
        calc
          acc * (M * Real.exp M) + M = (acc * Real.exp M) * M + M := by
            rw [mul_comm M (Real.exp M), mul_assoc]
          _ = (acc * Real.exp M) * M + 1 * M := by
            conv_lhs => arg 2; rw [← one_mul M]
          _ = (acc * Real.exp M + 1) * M := by rw [add_mul]
      rw [hshift]
      refine mul_le_mul_of_nonneg_right ?_ hM
      calc
        acc * Real.exp M + 1 ≤ acc * Real.exp K + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hK) hacc) le_rfl
        _ = Real.exp K * acc + 1 := by rw [mul_comm]
        _ = 1 + Real.exp K * acc := by rw [add_comm]
        _ = amplitude := rfl
    refine mul_le_mul_of_nonneg_left ?_ (hS i)
    rw [hW]
    refine le_trans (mul_exp_mono hbeta0 hbeta) ?_
    calc
      (amplitude * M) * Real.exp (amplitude * M)
          ≤ (amplitude * M) * Real.exp (amplitude * K) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hK hamp))
          (mul_nonneg hamp hM)
      _ = amplitude * Real.exp (amplitude * K) * M := by ac_rfl
      _ ≤ amplitude * Real.exp (amplitude * K) * (M * Real.exp M) := by
        have hMexp : M ≤ M * Real.exp M := by
          have h1 : 1 * M ≤ Real.exp M * M :=
            mul_le_mul_of_nonneg_right (Real.one_le_exp hM) hM
          rw [one_mul] at h1
          rwa [mul_comm (Real.exp M) M] at h1
        exact mul_le_mul_of_nonneg_left hMexp (mul_nonneg hamp (Real.exp_nonneg _))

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

/-- From the next band on, a fringe scale gap is a reference-factor majorant
times the order-one defect of the fringe background estimate.
Source: 04-calculus.tex:324–329. -/
theorem fringe_rate_gap_exponential {ι : Type} {Rq : PacketRequest m n k b}
    {A : ControlledPacketTests F b Rq ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : UniformPacketBounds A E) (idx : ι) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room sign j).fringe)
    (hready : B.threshold.Ready (A.test idx).path z.re) :
    ∃ (room : CurrentRoom C sign j)
      (outer : CurrentRoom C sign ⟨j.val + 1, hj⟩),
      (A.test idx).input z ∈ room.domain ∩ outer.domain ∧
      ∀ i, (⟨j.val + 1, hj⟩ : Fin m) ≤ i →
        ‖room.scaleValue i ((A.test idx).input z) -
            outer.scaleValue i ((A.test idx).input z)‖ ≤
          Real.exp ((A.test idx).path.referenceLog i z.re +
              (A.test idx).geometry.error.value z.re) *
            (rateGapMajorant F B.constant
              (fun l => Real.exp ((A.test idx).path.referenceLog l z.re +
                (A.test idx).geometry.error.value z.re)) i *
            ((B.constant * Real.exp (-B.fringePrecision *
                (((A.test idx).geometry.determination sign j).scale j z).re)) *
              Real.exp (B.constant * Real.exp (-B.fringePrecision *
                (((A.test idx).geometry.determination sign j).scale j z).re)))) := by
  obtain ⟨room, outer, hx, hgap⟩ :=
    fringe_rate_gap_reference B idx sign j hj hz hready
  refine ⟨room, outer, hx, ?_⟩
  set M : ℝ := B.constant * Real.exp (-B.fringePrecision *
    (((A.test idx).geometry.determination sign j).scale j z).re)
  have hM : 0 ≤ M := mul_nonneg B.constant_positive.le (Real.exp_pos _).le
  have hMK : M ≤ B.constant := by
    refine mul_le_of_le_one_right B.constant_positive.le ?_
    refine Real.exp_le_one_iff.mpr ?_
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg B.fringePrecision_positive.le
      (fringe_diagonal_real_nonneg idx sign j hz))
  intro i hi
  refine le_trans (hgap i hi) ?_
  exact rateGapBudget_majorized F
    (fun l => Real.exp ((A.test idx).path.referenceLog l z.re +
      (A.test idx).geometry.error.value z.re))
    hM hMK (fun _ => Real.exp_nonneg _) i

end Hilbert16.ExponentialMonomial

#print axioms Hilbert16.ExponentialMonomial.exists_band_room
#print axioms Hilbert16.ExponentialMonomial.room_matches_determination
#print axioms Hilbert16.ExponentialMonomial.exists_fringe_adjacent_rooms
#print axioms Hilbert16.ExponentialMonomial.fringe_free_rate_gap
#print axioms Hilbert16.ExponentialMonomial.fringe_last_rate_gap
#print axioms Hilbert16.ExponentialMonomial.fringe_rate_gaps
#print axioms Hilbert16.ExponentialMonomial.fringe_rate_gap_bound
#print axioms Hilbert16.ExponentialMonomial.fringe_outer_scale_norm
#print axioms Hilbert16.ExponentialMonomial.fringe_last_rate_reference
#print axioms Hilbert16.ExponentialMonomial.rateGapBudget_nonneg
#print axioms Hilbert16.ExponentialMonomial.rateGapBudget_mono
#print axioms Hilbert16.ExponentialMonomial.fringe_rate_gap_reference
#print axioms Hilbert16.ExponentialMonomial.rateGapMajorant_nonneg
#print axioms Hilbert16.ExponentialMonomial.rateGapBudget_majorized
#print axioms Hilbert16.ExponentialMonomial.fringe_diagonal_real_nonneg
#print axioms Hilbert16.ExponentialMonomial.fringe_rate_gap_exponential
