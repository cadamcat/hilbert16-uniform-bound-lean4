import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Pending.TailRequestedMono
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.Working
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.TailWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Tails from band expansions

Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

local instance (priority := low) : ∀ p : Prop, Decidable p := Classical.propDecidable

local instance : DecidableEq (NormalizationRequest m) := Classical.decEq _

private theorem max_pair (x y w : ℝ) :
    max (max x w) (max y w) = max (max x y) w := by
  apply le_antisymm
  · apply max_le
    · exact max_le (le_trans (le_max_left x y) (le_max_left _ _)) (le_max_right _ _)
    · exact max_le (le_trans (le_max_right x y) (le_max_left _ _)) (le_max_right _ _)
  · apply max_le
    · exact max_le (le_trans (le_max_left x w) (le_max_left _ _))
        (le_trans (le_max_left y w) (le_max_right _ _))
    · exact le_trans (le_max_right x w) (le_max_left _ _)

private theorem req_refines_refl (R : PacketRequest m n k b) : R.Refines R :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

private theorem req_refines_trans {R O Q : PacketRequest m n k b} (hRO : R.Refines O)
    (hOQ : O.Refines Q) : R.Refines Q := by
  rcases hRO with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, htaylor, hb, hs, hg, hr⟩
  rcases hOQ with ⟨hl', hj', hd', hu', hw', he', ht', hn', hjet', htaylor', hb', hs', hg', hr'⟩
  exact ⟨hl.trans hl', hj.trans hj', hd.trans hd', fun u h => hu' u (hu u h), hw.trans hw',
    fun j => (he' j).trans (he j), fun t h => ht' t (ht t h), hn.trans hn', hjet.trans hjet',
    htaylor.trans htaylor', hb.trans hb', hs'.trans hs, hg'.trans hg, fun U h => hr' U (hr U h)⟩

/-- The intersection of two ordinary rooms around the same germ. -/
private def roomInter (X Y : OrdinaryRoom n b) : OrdinaryRoom n b where
  smaller := X.smaller ∩ Y.smaller
  larger := X.larger ∩ Y.larger
  smaller_open := X.smaller_open.inter Y.smaller_open
  larger_open := X.larger_open.inter Y.larger_open
  smaller_convex := X.smaller_convex.inter Y.smaller_convex
  larger_convex := X.larger_convex.inter Y.larger_convex
  contains_germ := ⟨X.contains_germ, Y.contains_germ⟩
  compact_closure := X.compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)
  larger_compact_closure := X.larger_compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)
  closure_inside := fun _ hx =>
    ⟨X.closure_inside (closure_mono Set.inter_subset_left hx),
      Y.closure_inside (closure_mono Set.inter_subset_right hx)⟩
  slack := min X.slack Y.slack
  slack_positive := lt_min X.slack_positive Y.slack_positive
  slack_ball := fun x hx =>
    Set.subset_inter
      ((Metric.ball_subset_ball (min_le_left _ _)).trans
        (X.slack_ball x (closure_mono Set.inter_subset_left hx)))
      ((Metric.ball_subset_ball (min_le_right _ _)).trans
        (Y.slack_ball x (closure_mono Set.inter_subset_right hx)))

/-- Union of two finite requests. Angular buffers stay with the left request, so two loose
preparations of one request have a loose union. -/
private def unionReq (X Y : PacketRequest m n k b) : PacketRequest m n k b where
  labels := X.labels ∪ Y.labels
  retainedJoins := X.retainedJoins ∪ Y.retainedJoins
  domainUses := X.domainUses ++ Y.domainUses
  minimumSideWeight := max X.minimumSideWeight Y.minimumSideWeight
  minimumSideWeight_positive := lt_max_of_lt_left X.minimumSideWeight_positive
  maximumJoinEpsilon := fun j => min (X.maximumJoinEpsilon j) (Y.maximumJoinEpsilon j)
  maximumJoinEpsilon_positive := fun j =>
    lt_min (X.maximumJoinEpsilon_positive j) (Y.maximumJoinEpsilon_positive j)
  derivatives := X.derivatives ∪ Y.derivatives
  derivatives_sublist := X.derivatives_sublist.union Y.derivatives_sublist
  transitions := X.transitions ++ Y.transitions
  normalizations := X.normalizations ∪ Y.normalizations
  jetOrder := max X.jetOrder Y.jetOrder
  taylorOrder := max X.taylorOrder Y.taylorOrder
  backstep := max X.backstep Y.backstep
  backstep_positive := lt_max_of_lt_left X.backstep_positive
  angularBufferPowers := X.angularBufferPowers
  safeIntervalLength := min X.safeIntervalLength Y.safeIntervalLength
  safeIntervalLength_positive :=
    lt_min X.safeIntervalLength_positive Y.safeIntervalLength_positive
  collarWindowConstant := max X.collarWindowConstant Y.collarWindowConstant
  collarWindowConstant_positive := lt_max_of_lt_left X.collarWindowConstant_positive
  ordinary := roomInter X.ordinary Y.ordinary
  ordinaryDomainRequirements := X.ordinaryDomainRequirements ++ Y.ordinaryDomainRequirements

private theorem unionReq_labels (X Y : PacketRequest m n k b) :
    (unionReq X Y).labels = X.labels ∪ Y.labels := rfl

private theorem unionReq_uses (X Y : PacketRequest m n k b) :
    (unionReq X Y).domainUses = X.domainUses ++ Y.domainUses := rfl

private theorem unionReq_transitions (X Y : PacketRequest m n k b) :
    (unionReq X Y).transitions = X.transitions ++ Y.transitions := rfl

private theorem unionReq_derivatives (X Y : PacketRequest m n k b) :
    (unionReq X Y).derivatives = X.derivatives ∪ Y.derivatives := rfl

private theorem unionReq_jetOrder (X Y : PacketRequest m n k b) :
    (unionReq X Y).jetOrder = max X.jetOrder Y.jetOrder := rfl

private theorem unionReq_taylorOrder (X Y : PacketRequest m n k b) :
    (unionReq X Y).taylorOrder = max X.taylorOrder Y.taylorOrder := rfl

private theorem unionReq_refines_left (X Y : PacketRequest m n k b) : X.Refines (unionReq X Y) :=
  ⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left,
    fun _ hu => List.mem_append_left _ hu, le_max_left _ _, fun _ => min_le_left _ _,
    fun _ ht => List.mem_append_left _ ht, Finset.subset_union_left, le_max_left _ _,
    le_max_left _ _, le_max_left _ _, Set.inter_subset_left, Set.inter_subset_left,
    fun _ hU => List.mem_append_left _ hU⟩

private theorem unionReq_refines_right (X Y : PacketRequest m n k b) : Y.Refines (unionReq X Y) :=
  ⟨Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_right,
    fun _ hu => List.mem_append_right _ hu, le_max_right _ _, fun _ => min_le_right _ _,
    fun _ ht => List.mem_append_right _ ht, Finset.subset_union_right, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, Set.inter_subset_right, Set.inter_subset_right,
    fun _ hU => List.mem_append_right _ hU⟩

private theorem unionReq_loose {X Y R : PacketRequest m n k b} (hX : RequestControlsLoose X R)
    (hY : RequestControlsLoose Y R) : RequestControlsLoose (unionReq X Y) R where
  retainedJoins := by
    show X.retainedJoins ∪ Y.retainedJoins = R.retainedJoins
    rw [hX.retainedJoins, hY.retainedJoins, Finset.union_self]
  derivatives := hX.derivatives.trans Finset.subset_union_left
  minimumSideWeight := by
    show max X.minimumSideWeight Y.minimumSideWeight = R.minimumSideWeight
    rw [hX.minimumSideWeight, hY.minimumSideWeight, max_self]
  maximumJoinEpsilon := by
    show (fun j => min (X.maximumJoinEpsilon j) (Y.maximumJoinEpsilon j)) = R.maximumJoinEpsilon
    rw [hX.maximumJoinEpsilon, hY.maximumJoinEpsilon]
    funext j
    exact min_self _
  normalizations := by
    show X.normalizations ∪ Y.normalizations = R.normalizations
    rw [hX.normalizations, hY.normalizations, Finset.union_self]
  jetOrder := hX.jetOrder.trans (le_max_left _ _)
  taylorOrder := hX.taylorOrder.trans (le_max_left _ _)
  backstep := by
    show max X.backstep Y.backstep = R.backstep
    rw [hX.backstep, hY.backstep, max_self]
  angularBufferPowers := hX.angularBufferPowers
  safeIntervalLength := by
    show min X.safeIntervalLength Y.safeIntervalLength = R.safeIntervalLength
    rw [hX.safeIntervalLength, hY.safeIntervalLength, min_self]
  collarWindowConstant := by
    show max X.collarWindowConstant Y.collarWindowConstant = R.collarWindowConstant
    rw [hX.collarWindowConstant, hY.collarWindowConstant, max_self]

private theorem unionReq_raiseSideWeight (X Y : PacketRequest m n k b) (W : ℝ) :
    unionReq (X.raiseSideWeight W) (Y.raiseSideWeight W) = (unionReq X Y).raiseSideWeight W := by
  simp only [unionReq, PacketRequest.raiseSideWeight, roomInter, max_pair]

private theorem unionReq_zero {i : Fin m} {π : Space i.val} {X Y : PacketRequest m n k b}
    (hX : ZeroPrefixTailRequest i π X) (hY : ZeroPrefixTailRequest i π Y) :
    ZeroPrefixTailRequest i π (unionReq X Y) := by
  refine ⟨?_, ?_⟩
  · intro sign α hα
    rw [unionReq_labels, Finset.mem_union] at hα
    rcases hα with hα | hα
    · exact hX.1 sign α hα
    · exact hY.1 sign α hα
  · intro t ht
    rw [unionReq_transitions, List.mem_append] at ht
    rcases ht with ht | ht
    · exact hX.2 t ht
    · exact hY.2 t ht

private theorem unionReq_guarded {X Y : PacketRequest m n k b} (hX : TailUsesGuarded X)
    (hY : TailUsesGuarded Y) : TailUsesGuarded (unionReq X Y) := by
  intro u hu hnone
  rw [unionReq_uses, List.mem_append] at hu
  rcases hu with hu | hu
  · exact hX u hu hnone
  · exact hY u hu hnone

private def joinReqs (base : PacketRequest m n k b) (ps : List (PacketRequest m n k b)) :
    PacketRequest m n k b :=
  ps.foldl unionReq base

private theorem joinReqs_nil (base : PacketRequest m n k b) : joinReqs base [] = base := rfl

private theorem joinReqs_cons (base p : PacketRequest m n k b) (ps : List (PacketRequest m n k b)) :
    joinReqs base (p :: ps) = joinReqs (unionReq base p) ps := rfl

private theorem joinReqs_refines_base (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) : base.Refines (joinReqs base ps) := by
  induction ps generalizing base with
  | nil => simpa [joinReqs] using req_refines_refl base
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact req_refines_trans (unionReq_refines_left base p) (ih _)

private theorem joinReqs_loose (base : PacketRequest m n k b) (ps : List (PacketRequest m n k b))
    {R : PacketRequest m n k b} (hbase : RequestControlsLoose base R)
    (hps : ∀ p ∈ ps, RequestControlsLoose p R) : RequestControlsLoose (joinReqs base ps) R := by
  induction ps generalizing base with
  | nil => simpa [joinReqs] using hbase
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact ih _ (unionReq_loose hbase (hps p ((List.mem_cons_self : p ∈ p :: ps))))
      (fun q hq => hps q (List.mem_cons_of_mem p hq))

private theorem joinReqs_jetOrder (base : PacketRequest m n k b) (ps : List (PacketRequest m n k b))
    {N : ℕ} (hbase : base.jetOrder = N) (hps : ∀ p ∈ ps, p.jetOrder = N) :
    (joinReqs base ps).jetOrder = N := by
  induction ps generalizing base with
  | nil => simpa [joinReqs] using hbase
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact ih _ (by rw [unionReq_jetOrder, hbase, hps p ((List.mem_cons_self : p ∈ p :: ps)), max_self])
      (fun q hq => hps q (List.mem_cons_of_mem p hq))

private theorem joinReqs_taylorOrder (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) {N : ℕ} (hbase : base.taylorOrder = N)
    (hps : ∀ p ∈ ps, p.taylorOrder = N) : (joinReqs base ps).taylorOrder = N := by
  induction ps generalizing base with
  | nil => simpa [joinReqs] using hbase
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact ih _ (by rw [unionReq_taylorOrder, hbase, hps p ((List.mem_cons_self : p ∈ p :: ps)), max_self])
      (fun q hq => hps q (List.mem_cons_of_mem p hq))

private theorem joinReqs_zero {i : Fin m} {π : Space i.val} (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) (hbase : ZeroPrefixTailRequest i π base)
    (hps : ∀ p ∈ ps, ZeroPrefixTailRequest i π p) :
    ZeroPrefixTailRequest i π (joinReqs base ps) := by
  induction ps generalizing base with
  | nil => simpa [joinReqs] using hbase
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact ih _ (unionReq_zero hbase (hps p ((List.mem_cons_self : p ∈ p :: ps))))
      (fun q hq => hps q (List.mem_cons_of_mem p hq))

private theorem joinReqs_guarded (base : PacketRequest m n k b) (ps : List (PacketRequest m n k b))
    (hbase : TailUsesGuarded base) (hps : ∀ p ∈ ps, TailUsesGuarded p) :
    TailUsesGuarded (joinReqs base ps) := by
  induction ps generalizing base with
  | nil => simpa [joinReqs] using hbase
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact ih _ (unionReq_guarded hbase (hps p ((List.mem_cons_self : p ∈ p :: ps))))
      (fun q hq => hps q (List.mem_cons_of_mem p hq))

private theorem joinReqs_raise (base : PacketRequest m n k b) (ps : List (PacketRequest m n k b))
    (W : ℝ) :
    joinReqs (base.raiseSideWeight W) (ps.map (·.raiseSideWeight W)) =
      (joinReqs base ps).raiseSideWeight W := by
  induction ps generalizing base with
  | nil => simp [joinReqs, List.map]
  | cons p ps ih =>
    simp only [List.map_cons, joinReqs_cons]
    rw [unionReq_raiseSideWeight]
    exact ih (unionReq base p)

private theorem joinReqs_mem_labels (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) (x : Bool × PacketLabel m) :
    x ∈ (joinReqs base ps).labels ↔ x ∈ base.labels ∨ ∃ p ∈ ps, x ∈ p.labels := by
  induction ps generalizing base with
  | nil => simp [joinReqs]
  | cons p ps ih =>
    rw [joinReqs_cons, ih]
    constructor
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · rw [unionReq_labels, Finset.mem_union] at hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨p, (List.mem_cons_self : p ∈ p :: ps), hx⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hx⟩
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · exact Or.inl (by rw [unionReq_labels, Finset.mem_union]; exact Or.inl hx)
      · rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inl (by rw [unionReq_labels, Finset.mem_union]; exact Or.inr hx)
        · exact Or.inr ⟨q, hq, hx⟩

private theorem joinReqs_mem_uses (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) (u : PacketDomainUse m) :
    u ∈ (joinReqs base ps).domainUses ↔ u ∈ base.domainUses ∨ ∃ p ∈ ps, u ∈ p.domainUses := by
  induction ps generalizing base with
  | nil => simp [joinReqs]
  | cons p ps ih =>
    rw [joinReqs_cons, ih]
    constructor
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · rw [unionReq_uses, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨p, (List.mem_cons_self : p ∈ p :: ps), hx⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hx⟩
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · exact Or.inl (by rw [unionReq_uses, List.mem_append]; exact Or.inl hx)
      · rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inl (by rw [unionReq_uses, List.mem_append]; exact Or.inr hx)
        · exact Or.inr ⟨q, hq, hx⟩

private theorem joinReqs_mem_transitions (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) (t : TransitionRequest m) :
    t ∈ (joinReqs base ps).transitions ↔
      t ∈ base.transitions ∨ ∃ p ∈ ps, t ∈ p.transitions := by
  induction ps generalizing base with
  | nil => simp [joinReqs]
  | cons p ps ih =>
    rw [joinReqs_cons, ih]
    constructor
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · rw [unionReq_transitions, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨p, (List.mem_cons_self : p ∈ p :: ps), hx⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hx⟩
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · exact Or.inl (by rw [unionReq_transitions, List.mem_append]; exact Or.inl hx)
      · rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inl (by rw [unionReq_transitions, List.mem_append]; exact Or.inr hx)
        · exact Or.inr ⟨q, hq, hx⟩

private theorem joinReqs_mem_derivatives (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) (w : List (ComplexDerivativeSlot (n + k))) :
    w ∈ (joinReqs base ps).derivatives ↔
      w ∈ base.derivatives ∨ ∃ p ∈ ps, w ∈ p.derivatives := by
  induction ps generalizing base with
  | nil => simp [joinReqs]
  | cons p ps ih =>
    rw [joinReqs_cons, ih]
    constructor
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · rw [unionReq_derivatives, Finset.mem_union] at hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨p, (List.mem_cons_self : p ∈ p :: ps), hx⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hx⟩
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · exact Or.inl (by rw [unionReq_derivatives, Finset.mem_union]; exact Or.inl hx)
      · rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inl (by rw [unionReq_derivatives, Finset.mem_union]; exact Or.inr hx)
        · exact Or.inr ⟨q, hq, hx⟩

private theorem joinReqs_smaller_subset_base (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) :
    (joinReqs base ps).ordinary.smaller ⊆ base.ordinary.smaller := by
  induction ps generalizing base with
  | nil => simp [joinReqs]
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact (ih (unionReq base p)).trans (by
      simp only [unionReq, roomInter]
      exact Set.inter_subset_left)

private theorem joinReqs_larger_subset_base (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) :
    (joinReqs base ps).ordinary.larger ⊆ base.ordinary.larger := by
  induction ps generalizing base with
  | nil => simp [joinReqs]
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact (ih (unionReq base p)).trans (by
      simp only [unionReq, roomInter]
      exact Set.inter_subset_left)

private theorem joinReqs_smaller_subset_part (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) {p : PacketRequest m n k b} (hp : p ∈ ps) :
    (joinReqs base ps).ordinary.smaller ⊆ p.ordinary.smaller := by
  induction ps generalizing base with
  | nil => cases hp
  | cons q ps ih =>
    rw [joinReqs_cons]
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (joinReqs_smaller_subset_base (unionReq base p) ps).trans (by
        simp only [unionReq, roomInter]
        exact Set.inter_subset_right)
    · exact ih (unionReq base q) hp

private theorem joinReqs_larger_subset_part (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) {p : PacketRequest m n k b} (hp : p ∈ ps) :
    (joinReqs base ps).ordinary.larger ⊆ p.ordinary.larger := by
  induction ps generalizing base with
  | nil => cases hp
  | cons q ps ih =>
    rw [joinReqs_cons]
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (joinReqs_larger_subset_base (unionReq base p) ps).trans (by
        simp only [unionReq, roomInter]
        exact Set.inter_subset_right)
    · exact ih (unionReq base q) hp

private theorem joinReqs_smaller_of_subset (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) {s : Set (ComplexSpace n)}
    (hbase : s ⊆ base.ordinary.smaller) (hps : ∀ p ∈ ps, s ⊆ p.ordinary.smaller) :
    s ⊆ (joinReqs base ps).ordinary.smaller := by
  induction ps generalizing base with
  | nil => simpa [joinReqs] using hbase
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact ih (unionReq base p)
      (by
        intro x hx
        exact ⟨hbase hx, hps p ((List.mem_cons_self : p ∈ p :: ps)) hx⟩)
      (fun q hq => hps q (List.mem_cons_of_mem p hq))

private theorem joinReqs_larger_of_subset (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) {s : Set (ComplexSpace n)}
    (hbase : s ⊆ base.ordinary.larger) (hps : ∀ p ∈ ps, s ⊆ p.ordinary.larger) :
    s ⊆ (joinReqs base ps).ordinary.larger := by
  induction ps generalizing base with
  | nil => simpa [joinReqs] using hbase
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact ih (unionReq base p)
      (by
        intro x hx
        exact ⟨hbase hx, hps p ((List.mem_cons_self : p ∈ p :: ps)) hx⟩)
      (fun q hq => hps q (List.mem_cons_of_mem p hq))

private theorem snoc_eq_pi {n : ℕ} (π : Fin n → ℝ) (a : ℝ) {v : ℕ} (hv : v < n)
    (hv' : v < n + 1) : (Fin.snoc π a : Fin (n + 1) → ℝ) ⟨v, hv'⟩ = π ⟨v, hv⟩ := by
  have hidx : (⟨v, hv'⟩ : Fin (n + 1)) = Fin.castSucc (⟨v, hv⟩ : Fin n) := Fin.ext rfl
  rw [hidx, Fin.snoc_castSucc]

private theorem snoc_eq_last {n : ℕ} (π : Fin n → ℝ) (a : ℝ) (hv' : n < n + 1) :
    (Fin.snoc π a : Fin (n + 1) → ℝ) ⟨n, hv'⟩ = a := by
  have hidx : (⟨n, hv'⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (Fin.val_last n).symm
  rw [hidx, Fin.snoc_last]

/-- A transition at a band beyond `i`, under the prefix `(π, a)`. -/
private def transInChild (i : Fin m) (π : Space i.val) (a : ℝ) (t : TransitionRequest m) : Prop :=
  ∃ h : i.val < t.band.val,
    (∀ l : Fin i.val, t.prefixValues ⟨l.val, lt_trans l.isLt h⟩ = π l) ∧
    t.prefixValues ⟨i.val, h⟩ = a

/-- The part of a request carried by the child `a`: the same controls, and only the labels,
main uses and transitions in that child. -/
def childReq (i : Fin m) (π : Space i.val) (a : ℝ) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with
    labels := R.labels.filter (fun sα => InChild i π a sα.2)
    domainUses := R.domainUses.filter (fun u => decide
      (u.backgroundNode = none ∧ InChild i π a u.label))
    transitions := R.transitions.filter (fun t => decide (transInChild i π a t)) }

private theorem childReq_raise (i : Fin m) (π : Space i.val) (a : ℝ) (R : PacketRequest m n k b)
    (W : ℝ) :
    childReq i π a (R.raiseSideWeight W) = (childReq i π a R).raiseSideWeight W := rfl

private theorem childReq_loose (i : Fin m) (π : Space i.val) (a : ℝ) (R : PacketRequest m n k b) :
    RequestControlsLoose (childReq i π a R) R where
  retainedJoins := rfl
  derivatives := subset_rfl
  minimumSideWeight := rfl
  maximumJoinEpsilon := rfl
  normalizations := rfl
  jetOrder := le_rfl
  taylorOrder := le_rfl
  backstep := rfl
  angularBufferPowers := rfl
  safeIntervalLength := rfl
  collarWindowConstant := rfl

private theorem childReq_guarded {i : Fin m} {π : Space i.val} {R : PacketRequest m n k b}
    (hR : TailUsesGuarded R) (a : ℝ) : TailUsesGuarded (childReq i π a R) := by
  intro u hu hnone
  exact hR u (List.mem_filter.mp hu).1 hnone

private theorem childReq_isPrefix (i : Fin m) (hi : i.val + 1 < m) (π : Space i.val) (a : ℝ)
    (R : PacketRequest m n k b) :
    PrefixTailRequest ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R) := by
  refine ⟨?_, ?_⟩
  · intro sign α hα
    have hin : InChild i π a α := (Finset.mem_filter.mp hα).2
    obtain ⟨hlt, _, _⟩ := hin
    exact Nat.succ_le_of_lt hlt
  · intro t ht
    have htc : transInChild i π a t := of_decide_eq_true (List.mem_filter.mp ht).2
    obtain ⟨hband, hπ, hcoord⟩ := htc
    refine ⟨(Fin.le_def).mpr (Nat.succ_le_of_lt hband), ?_⟩
    intro l hl
    have hl' : l.val < i.val + 1 := by
      change l.val < (⟨i.val + 1, hi⟩ : Fin m).val at hl
      simpa using hl
    by_cases hlt : l.val < i.val
    · have hlt' : l.val < t.band.val := lt_trans hlt hband
      rw [congrArg t.prefixValues (show l = ⟨l.val, hlt'⟩ from Fin.ext rfl)]
      rw [hπ ⟨l.val, hlt⟩]
      exact (snoc_eq_pi π a hlt hl').symm
    · have heq : l.val = i.val := by omega
      rw [congrArg t.prefixValues (show l = ⟨i.val, hband⟩ from Fin.ext heq), hcoord]
      have hlast : i.val < i.val + 1 := Nat.lt_succ_self _
      have hsn : (⟨l.val, hl'⟩ : Fin (i.val + 1)) = ⟨i.val, hlast⟩ := Fin.ext heq
      rw [hsn]
      exact (snoc_eq_last π a hlast).symm

private theorem tailRequested_isPrefix {i : Fin m} {π : Space i.val} {R : PacketRequest m n k b}
    (hR : PrefixTailRequest i π R) : PrefixTailRequest i π (tailRequested i π R) := by
  refine ⟨?_, hR.2⟩
  intro sign α hα
  simp only [tailRequested, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with hα | hα | hα
  · exact hR.1 sign α hα
  · cases hα
    exact le_rfl
  · cases hα
    exact le_rfl

private theorem tailRequested_loose (i : Fin m) (π : Space i.val) (R : PacketRequest m n k b) :
    RequestControlsLoose (tailRequested i π R) R where
  retainedJoins := rfl
  derivatives := subset_rfl
  minimumSideWeight := rfl
  maximumJoinEpsilon := rfl
  normalizations := rfl
  jetOrder := le_rfl
  taylorOrder := le_rfl
  backstep := rfl
  angularBufferPowers := rfl
  safeIntervalLength := rfl
  collarWindowConstant := rfl

private theorem tailRequested_raise (i : Fin m) (π : Space i.val) (R : PacketRequest m n k b)
    (W : ℝ) :
    tailRequested i π (R.raiseSideWeight W) = (tailRequested i π R).raiseSideWeight W := rfl

private theorem zeroPrefix_of_child {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val} {a : ℝ}
    {S : PacketRequest m n k b}
    (h : ZeroPrefixTailRequest ⟨i.val + 1, hi⟩ (Fin.snoc π a) S) :
    ZeroPrefixTailRequest i π S := by
  refine ⟨?_, ?_⟩
  · intro sign α hα
    exact Nat.le_trans (Nat.le_succ i.val) (h.1 sign α hα)
  · intro t ht
    obtain ⟨hband, hpref⟩ := h.2 t ht
    refine ⟨(Fin.le_def).mpr (Nat.le_trans (Nat.le_succ i.val) ((Fin.le_def).mp hband)), ?_⟩
    intro l hl hz
    have hl' : l.val < i.val + 1 := Nat.lt_succ_of_lt hl
    have hbandv : i.val + 1 ≤ t.band.val := (Fin.le_def).mp hband
    have hlt : l.val < t.band.val := Nat.lt_of_lt_of_le hl' hbandv
    have hidx : l = ⟨l.val, hlt⟩ := Fin.ext rfl
    have hsn := snoc_eq_pi π a hl hl'
    rw [hidx]
    exact hpref ⟨l.val, hlt⟩ hl' (by simpa [hsn] using hz)

/-- The band coordinate that a main use selects in the child tails. -/
private def bandFitKeyUse (i : Fin m) (u : PacketDomainUse m) : Option ℝ :=
  if h : u.backgroundNode = none ∧ i.val < u.label.1.val then
    some (u.label.2 ⟨i.val, h.2⟩)
  else none

/-- Coordinates at band `i` of later labels, transitions and main uses. -/
def bandChildKeys (i : Fin m) (R : PacketRequest m n k b) : List ℝ :=
  (R.labels.toList.filterMap fun sα =>
    if h : i.val < sα.2.1.val then some (sα.2.2 ⟨i.val, h⟩) else none) ++
  (R.transitions.filterMap fun t =>
    if h : i.val < t.band.val then some (t.prefixValues ⟨i.val, h⟩) else none) ++
  R.domainUses.filterMap (bandFitKeyUse i)

private theorem bandChildKeys_raise (i : Fin m) (R : PacketRequest m n k b) (W : ℝ) :
    bandChildKeys i (R.raiseSideWeight W) = bandChildKeys i R := rfl

private def childDemand {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (a : ℝ) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  (BD.tail a).demand (childReq i π a R) (childReq_isPrefix i hi π a R)

private theorem childDemand_raise {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (a : ℝ) (R : PacketRequest m n k b) (W : ℝ) :
    childDemand BD a (R.raiseSideWeight W) = (childDemand BD a R).raiseSideWeight W := by
  unfold childDemand
  have hpr : childReq_isPrefix i hi π a (R.raiseSideWeight W) =
      childReq_isPrefix i hi π a R := Subsingleton.elim _ _
  rw [hpr]
  exact (BD.tail a).demand_raiseSideWeight (childReq i π a R) (childReq_isPrefix i hi π a R) W

private theorem childDemand_loose {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (a : ℝ) (R : PacketRequest m n k b) :
    RequestControlsLoose (childDemand BD a R) R :=
  RequestControlsLoose.trans
    ((BD.tail a).demand_loose (childReq i π a R) (childReq_isPrefix i hi π a R))
    (childReq_loose i π a R)

private theorem childDemand_orders {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (a : ℝ) (R : PacketRequest m n k b) :
    (childDemand BD a R).jetOrder = R.jetOrder ∧
      (childDemand BD a R).taylorOrder = R.taylorOrder := by
  exact BD.tail_keeps a (childReq i π a R) (childReq_isPrefix i hi π a R)

private theorem childDemand_guarded {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (a : ℝ) {R : PacketRequest m n k b} (hR : TailUsesGuarded R) :
    TailUsesGuarded (childDemand BD a R) :=
  (BD.tail a).demand_guarded (childReq i π a R) (childReq_isPrefix i hi π a R)
    (childReq_guarded hR a)

private def demandParts {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) : List (PacketRequest m n k b) :=
  RE.demand R hR :: (bandChildKeys i R).map (fun a => childDemand BD a R)

private theorem demandParts_raise {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : ℝ) :
    demandParts BA RE (R.raiseSideWeight W) hR =
      (demandParts BA RE R hR).map (·.raiseSideWeight W) := by
  unfold demandParts
  rw [bandChildKeys_raise]
  have hfun : (fun a => childDemand BD a (R.raiseSideWeight W)) =
      (fun a => (childDemand BD a R).raiseSideWeight W) := by
    funext a
    exact childDemand_raise BD a R W
  rw [hfun]
  refine congrArg₂ List.cons (RE.demand_raiseSideWeight R hR W) ?_
  rw [List.map_map]
  rfl

def bandDemand {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) : PacketRequest m n k b :=
  joinReqs (tailRequested i π R) (demandParts BA RE R hR)

private theorem bandDemand_loose {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) :
    RequestControlsLoose (bandDemand BA RE R hR) R := by
  refine joinReqs_loose _ _ (tailRequested_loose i π R) ?_
  intro p hp
  simp only [demandParts, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨a, _, rfl⟩
  · exact RE.demand_loose R hR
  · exact childDemand_loose BD a R

private theorem bandDemand_jet {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) :
    (bandDemand BA RE R hR).jetOrder = R.jetOrder := by
  refine joinReqs_jetOrder _ _ rfl ?_
  intro p hp
  simp only [demandParts, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨a, _, rfl⟩
  · exact (RE.demand_orders R hR).1
  · exact (childDemand_orders BD a R).1

private theorem bandDemand_taylor {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) :
    (bandDemand BA RE R hR).taylorOrder = R.taylorOrder := by
  refine joinReqs_taylorOrder _ _ rfl ?_
  intro p hp
  simp only [demandParts, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨a, _, rfl⟩
  · exact (RE.demand_orders R hR).2
  · exact (childDemand_orders BD a R).2

private theorem bandDemand_guarded {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (hG : TailUsesGuarded R) :
    TailUsesGuarded (bandDemand BA RE R hR) := by
  refine joinReqs_guarded _ _ hG ?_
  intro p hp
  simp only [demandParts, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨a, _, rfl⟩
  · exact RE.demand_guarded R hR hG
  · exact childDemand_guarded BD a hG

private theorem bandDemand_raise {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : ℝ) :
    bandDemand BA RE (R.raiseSideWeight W) hR = (bandDemand BA RE R hR).raiseSideWeight W := by
  unfold bandDemand
  rw [tailRequested_raise, demandParts_raise BA RE R hR W]
  exact joinReqs_raise _ _ W

private theorem localFormula_cast {C : PacketCore Tag F n b} {g g' : LiftedFunction Tag (n + k)}
    (h : g = g') {f : PacketFormula C} (hf : LocalPacketFormula C g f) :
    LocalPacketFormula C g' f :=
  h ▸ hf

private theorem formula_of_band {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (BA : BandAtlas BD) :
    ∀ sign α, α.1.val ≠ m → ∃ f : PacketFormula C, LocalPacketFormula C (BA.atlas.raw sign α) f := by
  intro sign α hm
  by_cases hroot : α = ⟨i.castSucc, π⟩
  · rw [hroot]
    obtain ⟨f, hf⟩ := BD.root_formula sign
    exact ⟨f, localFormula_cast (BA.root_eq sign).symm hf⟩
  · by_cases hchild : ∃ a, InChild i π a α
    · obtain ⟨a, ha⟩ := hchild
      obtain ⟨f, hf⟩ := (BD.tail a).formula sign α hm
      exact ⟨f, localFormula_cast (BA.child_raw sign a α ha).symm hf⟩
    · have hother := BA.other_raw sign α hroot (fun a ha => hchild ⟨a, ha⟩)
      refine ⟨.constant 0, ⟨?_⟩⟩
      intro r x hx
      refine ⟨(BA.atlas.raw sign α).domain r, fun _ _ => 0,
        (BA.atlas.raw sign α).domain_open r, hx, subset_rfl, ?_, ?_, ?_⟩
      · intro _ ha
        cases ha
      · intro _ _
        trivial
      · intro y _
        rw [hother.2 r y]
        rfl

private theorem prefix_of_array {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) :
    ∀ sign ν, (BA.atlas.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < i.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ := by
  intro sign ν hν j hj
  rw [BA.array sign ν] at hν
  split_ifs at hν with hcond
  · exact hcond j hj
  · exact False.elim (hν rfl)

private theorem joinReqs_refines_part (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) {p : PacketRequest m n k b} (hp : p ∈ ps) :
    p.Refines (joinReqs base ps) := by
  induction ps generalizing base with
  | nil => cases hp
  | cons q ps ih =>
    rw [joinReqs_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact req_refines_trans (unionReq_refines_right base p) (joinReqs_refines_base _ _)
    · exact ih _ hp

private theorem bandChildKeys_mem_iff (i : Fin m) (R : PacketRequest m n k b) (a : ℝ) :
    a ∈ bandChildKeys i R ↔
      (∃ sign α, (sign, α) ∈ R.labels ∧ ∃ h : i.val < α.1.val, α.2 ⟨i.val, h⟩ = a) ∨
      (∃ t, t ∈ R.transitions ∧ ∃ h : i.val < t.band.val, t.prefixValues ⟨i.val, h⟩ = a) ∨
      (∃ u, u ∈ R.domainUses ∧ u.backgroundNode = none ∧ ∃ h : i.val < u.label.1.val, u.label.2 ⟨i.val, h⟩ = a) := by
  unfold bandChildKeys
  constructor
  · intro ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · rw [List.mem_filterMap] at ha
        rcases ha with ⟨sα, hsα, hsome⟩
        refine Or.inl ⟨sα.1, sα.2, Finset.mem_toList.mp hsα, ?_⟩
        by_cases h : i.val < sα.2.1.val
        · simp only [h, dite_true] at hsome
          exact ⟨h, Option.some.inj hsome⟩
        · simp only [h, dite_false] at hsome
          cases hsome
      · rw [List.mem_filterMap] at ha
        rcases ha with ⟨t, ht, hsome⟩
        refine Or.inr (Or.inl ⟨t, ht, ?_⟩)
        by_cases h : i.val < t.band.val
        · simp only [h, dite_true] at hsome
          exact ⟨h, Option.some.inj hsome⟩
        · simp only [h, dite_false] at hsome
          cases hsome
    · rw [List.mem_filterMap] at ha
      rcases ha with ⟨u, hu, hsome⟩
      unfold bandFitKeyUse at hsome
      by_cases h : u.backgroundNode = none ∧ i.val < u.label.1.val
      · rw [dif_pos h] at hsome
        exact Or.inr (Or.inr ⟨u, hu, h.1, h.2, Option.some.inj hsome⟩)
      · rw [dif_neg h] at hsome
        cases hsome
  · intro ha
    rcases ha with ⟨sign, α, hmem, h, heq⟩ | ⟨t, hmem, h, heq⟩ | ⟨u, hmem, main, h, heq⟩
    · apply List.mem_append_left
      apply List.mem_append_left
      rw [List.mem_filterMap]
      refine ⟨(sign, α), Finset.mem_toList.mpr hmem, ?_⟩
      simp [h, heq]
    · apply List.mem_append_left
      apply List.mem_append_right
      rw [List.mem_filterMap]
      refine ⟨t, hmem, ?_⟩
      simp [h, heq]
    · apply List.mem_append_right
      rw [List.mem_filterMap]
      refine ⟨u, hmem, ?_⟩
      unfold bandFitKeyUse
      rw [dif_pos ⟨main, h⟩, heq]

/-- A child transition carries the coordinate selecting the child.
When the input transition is kept, this same child is therefore
requested again, even if the labels and uses selecting children
change. The root and each child preserve the originating band.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:245–285,291–313`. -/
private theorem bandDemand_transitions {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (L R : PacketRequest m n k b) (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R) :
    TransitionOrigins L.transitions R.transitions (bandDemand BA RE L hL).transitions
      (bandDemand BA RE R hR).transitions := by
  intro t ht
  unfold bandDemand at ht ⊢
  rcases (joinReqs_mem_transitions _ _ _).mp ht with ht | ⟨P, hp, ht⟩
  · exact ⟨t, ht, rfl, fun h => (joinReqs_mem_transitions _ _ _).mpr (Or.inl h)⟩
  simp only [demandParts, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨a, _, rfl⟩
  · obtain ⟨u, hu, eq, use⟩ := RE.demand_transitions L R hL hR t ht
    exact ⟨u, hu, eq, fun h => (joinReqs_mem_transitions _ _ _).mpr
      (Or.inr ⟨RE.demand R hR, List.mem_cons_self, use h⟩)⟩
  obtain ⟨u, hu, eq, use⟩ := (BD.tail a).demand_transitions (childReq i π a L)
    (childReq i π a R) (childReq_isPrefix i hi π a L) (childReq_isPrefix i hi π a R) t ht
  obtain ⟨old, child⟩ := List.mem_filter.mp hu
  refine ⟨u, old, eq, ?_⟩
  intro kept
  have inside : transInChild i π a u := of_decide_eq_true child
  obtain ⟨small, _, coord⟩ := inside
  have key := (bandChildKeys_mem_iff i R a).mpr (Or.inr (Or.inl ⟨u, kept, small, coord⟩))
  exact (joinReqs_mem_transitions _ _ _).mpr (Or.inr ⟨childDemand BD a R,
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, key, rfl⟩), use (List.mem_filter.mpr ⟨kept, child⟩)⟩)

private theorem bandChildKeys_mono {L R : PacketRequest m n k b} (i : Fin m)
    (h : L.Refines R) {a : ℝ} (ha : a ∈ bandChildKeys i L) : a ∈ bandChildKeys i R := by
  rw [bandChildKeys_mem_iff] at ha ⊢
  rcases h with ⟨hlabels, _, _, huses, _, _, htrans, _⟩
  rcases ha with ⟨sign, α, hmem, hlt, heq⟩ | ⟨t, hmem, hlt, heq⟩ | ⟨u, hmem, main, hlt, heq⟩
  · exact Or.inl ⟨sign, α, hlabels hmem, hlt, heq⟩
  · exact Or.inr (Or.inl ⟨t, htrans t hmem, hlt, heq⟩)
  · exact Or.inr (Or.inr ⟨u, huses u hmem, main, hlt, heq⟩)

private theorem tailRequested_labels_subset {L R : PacketRequest m n k b}
    (h : L.labels ⊆ R.labels) (i : Fin m) (π : Space i.val) :
    (tailRequested i π L).labels ⊆ (tailRequested i π R).labels := by
  intro x hx
  simp only [tailRequested, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with hx | hx | hx
  · exact Or.inl (h hx)
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)

private theorem tailRequested_ge {L R : PacketRequest m n k b} (i : Fin m) (π : Space i.val)
    (h : L.GrowthExtension R) :
    (tailRequested i π L).GrowthExtension (tailRequested i π R) := by
  rcases h.refines with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, htaylor, hb, hs, hg⟩
  exact ⟨⟨tailRequested_labels_subset hl i π, hj, hd, hu, hw, he, ht, hn, hjet, htaylor, hb, hs, hg⟩,
    h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder, h.taylorOrder,
    h.backstep, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant⟩

private theorem childReq_ge (i : Fin m) (π : Space i.val) (a : ℝ) {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) :
    (childReq i π a L).GrowthExtension (childReq i π a R) := by
  rcases h.refines with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, htaylor, hb, hs, hg⟩
  refine ⟨⟨?_, hj, hd, ?_, hw, he, ?_, hn, hjet, htaylor, hb, hs, hg⟩, h.retainedJoins,
    h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder, h.taylorOrder, h.backstep,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxL, hin⟩
    exact Finset.mem_filter.mpr ⟨hl hxL, hin⟩
  · intro u hu'
    rcases List.mem_filter.mp hu' with ⟨huL, hdec⟩
    exact List.mem_filter.mpr ⟨hu u huL, hdec⟩
  · intro t ht'
    rcases List.mem_filter.mp ht' with ⟨htL, hdec⟩
    exact List.mem_filter.mpr ⟨ht t htL, hdec⟩

private theorem childDemand_ge {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (a : ℝ) {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) :
    (childDemand BD a L).GrowthExtension (childDemand BD a R) :=
  (BD.tail a).demand_growthExtension (childReq i π a L) (childReq i π a R)
    (childReq_isPrefix i hi π a L) (childReq_isPrefix i hi π a R) (childReq_ge i π a h)

private theorem re_mem_label {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} {BA : BandAtlas BD} (RE : BandRootEstimates BA)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest i π R) {sign : Bool} {α : PacketLabel m}
    (hα : (sign, α) ∈ (tailRequested i π R).labels) (hb : α.1.val = i.val) :
    (sign, α) ∈ (bandPart i π R).labels := by
  change (sign, α) ∈ (tailRequested i π R).labels.filter (fun x => x.2.1.val = i.val)
  exact Finset.mem_filter.mpr ⟨hα, hb⟩

/-- A refinement keeps the requirement list: each requirement of the first request is one of the
second. -/
private theorem req_refines_ordinaryDomain {X Y : PacketRequest m n k b} (h : X.Refines Y) :
    ∀ U ∈ X.ordinaryDomainRequirements, U ∈ Y.ordinaryDomainRequirements := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h14⟩
  exact h14

private theorem unionReq_ordinaryDomainRequirements (X Y : PacketRequest m n k b) :
    (unionReq X Y).ordinaryDomainRequirements =
      X.ordinaryDomainRequirements ++ Y.ordinaryDomainRequirements := rfl

private theorem joinReqs_mem_ordinaryDomainRequirements (base : PacketRequest m n k b)
    (ps : List (PacketRequest m n k b)) (U : Set (ComplexSpace n)) :
    U ∈ (joinReqs base ps).ordinaryDomainRequirements ↔
      U ∈ base.ordinaryDomainRequirements ∨ ∃ p ∈ ps, U ∈ p.ordinaryDomainRequirements := by
  induction ps generalizing base with
  | nil => simp [joinReqs]
  | cons p ps ih =>
    rw [joinReqs_cons, ih]
    constructor
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · rw [unionReq_ordinaryDomainRequirements, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨p, (List.mem_cons_self : p ∈ p :: ps), hx⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hx⟩
    · intro hx
      rcases hx with hx | ⟨q, hq, hx⟩
      · exact Or.inl (by
          rw [unionReq_ordinaryDomainRequirements, List.mem_append]; exact Or.inl hx)
      · rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inl (by
            rw [unionReq_ordinaryDomainRequirements, List.mem_append]; exact Or.inr hx)
        · exact Or.inr ⟨q, hq, hx⟩

private theorem bandDemand_ge {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (hLR : L.GrowthExtension R) :
    (bandDemand BA RE L hL).GrowthExtension (bandDemand BA RE R hR) := by
  let DL := bandDemand BA RE L hL
  let DR := bandDemand BA RE R hR
  have hLl := bandDemand_loose BA RE L hL
  have hRl := bandDemand_loose BA RE R hR
  have hRe := RE.demand_growthExtension L R hL hR hLR
  rcases hLR.refines with ⟨hlab, _, _, huse, hweight, _, htrans, _, _, _, _, hsmall, hlarge, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [bandDemand] at hx
      rw [joinReqs_mem_labels] at hx
      rcases hx with hx | ⟨p, hp, hx⟩
      · exact (joinReqs_mem_labels _ _ _).2
          (Or.inl (tailRequested_labels_subset hlab i π hx))
      · simp only [demandParts, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨a, ha, rfl⟩
        · exact (joinReqs_mem_labels _ _ _).2
            (Or.inr ⟨RE.demand R hR, List.mem_cons_self, hRe.refines.1 hx⟩)
        · have haR := bandChildKeys_mono i hLR.refines ha
          have hch := (childDemand_ge BD a hLR).refines.1 hx
          exact (joinReqs_mem_labels _ _ _).2
            (Or.inr ⟨childDemand BD a R,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, haR, rfl⟩), hch⟩)
    · intro j hj
      rw [hLl.retainedJoins] at hj
      rw [← hLR.retainedJoins] at hj
      rw [← hRl.retainedJoins] at hj
      exact hj
    · intro w hw
      simp only [bandDemand] at hw
      rw [joinReqs_mem_derivatives] at hw
      rcases hw with hw | ⟨p, hp, hw⟩
      · have hwL : w ∈ L.derivatives := by simpa [tailRequested] using hw
        have hwR : w ∈ R.derivatives := hLR.derivatives hwL
        exact (joinReqs_mem_derivatives _ _ _).2 (Or.inl (by simpa [tailRequested] using hwR))
      · simp only [demandParts, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨a, ha, rfl⟩
        · exact (joinReqs_mem_derivatives _ _ _).2
            (Or.inr ⟨RE.demand R hR, List.mem_cons_self, hRe.derivatives hw⟩)
        · have haR := bandChildKeys_mono i hLR.refines ha
          exact (joinReqs_mem_derivatives _ _ _).2
            (Or.inr ⟨childDemand BD a R,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, haR, rfl⟩),
              (childDemand_ge BD a hLR).derivatives hw⟩)
    · intro u hu
      simp only [bandDemand] at hu
      rw [joinReqs_mem_uses] at hu
      rcases hu with hu | ⟨p, hp, hu⟩
      · exact (joinReqs_mem_uses _ _ _).2 (Or.inl (by simpa [tailRequested] using huse u hu))
      · simp only [demandParts, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨a, ha, rfl⟩
        · exact (joinReqs_mem_uses _ _ _).2
            (Or.inr ⟨RE.demand R hR, List.mem_cons_self, hRe.refines.2.2.2.1 u hu⟩)
        · have haR := bandChildKeys_mono i hLR.refines ha
          exact (joinReqs_mem_uses _ _ _).2
            (Or.inr ⟨childDemand BD a R,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, haR, rfl⟩),
              (childDemand_ge BD a hLR).refines.2.2.2.1 u hu⟩)
    · calc
        DL.minimumSideWeight = L.minimumSideWeight := hLl.minimumSideWeight
        _ ≤ R.minimumSideWeight := hweight
        _ = DR.minimumSideWeight := hRl.minimumSideWeight.symm
    · intro j
      have hEq : DR.maximumJoinEpsilon j = DL.maximumJoinEpsilon j := by
        calc
          DR.maximumJoinEpsilon j = R.maximumJoinEpsilon j := congrFun hRl.maximumJoinEpsilon j
          _ = L.maximumJoinEpsilon j := congrFun hLR.maximumJoinEpsilon j
          _ = DL.maximumJoinEpsilon j := (congrFun hLl.maximumJoinEpsilon j).symm
      exact le_of_eq hEq
    · intro t ht
      simp only [bandDemand] at ht
      rw [joinReqs_mem_transitions] at ht
      rcases ht with ht | ⟨p, hp, ht⟩
      · exact (joinReqs_mem_transitions _ _ _).2
          (Or.inl (by simpa [tailRequested] using htrans t ht))
      · simp only [demandParts, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨a, ha, rfl⟩
        · exact (joinReqs_mem_transitions _ _ _).2
            (Or.inr ⟨RE.demand R hR, List.mem_cons_self, hRe.refines.2.2.2.2.2.2.1 t ht⟩)
        · have haR := bandChildKeys_mono i hLR.refines ha
          exact (joinReqs_mem_transitions _ _ _).2
            (Or.inr ⟨childDemand BD a R,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, haR, rfl⟩),
              (childDemand_ge BD a hLR).refines.2.2.2.2.2.2.1 t ht⟩)
    · intro ν hν
      rw [hLl.normalizations] at hν
      rw [← hLR.normalizations] at hν
      rw [← hRl.normalizations] at hν
      exact hν
    · calc
        DL.jetOrder = L.jetOrder := bandDemand_jet BA RE L hL
        _ ≤ R.jetOrder := le_of_eq hLR.jetOrder.symm
        _ = DR.jetOrder := (bandDemand_jet BA RE R hR).symm
    · calc
        DL.taylorOrder = L.taylorOrder := bandDemand_taylor BA RE L hL
        _ ≤ R.taylorOrder := le_of_eq hLR.taylorOrder.symm
        _ = DR.taylorOrder := (bandDemand_taylor BA RE R hR).symm
    · calc
        DL.backstep = L.backstep := hLl.backstep
        _ ≤ R.backstep := le_of_eq hLR.backstep.symm
        _ = DR.backstep := hRl.backstep.symm
    · intro x hx
      have hsub : DR.ordinary.smaller ⊆ DL.ordinary.smaller := by
        refine joinReqs_smaller_of_subset (tailRequested i π L) (demandParts BA RE L hL) ?_ ?_
        · intro y hy
          have hyR : y ∈ R.ordinary.smaller := by
            simpa [tailRequested] using
              joinReqs_smaller_subset_base (tailRequested i π R) (demandParts BA RE R hR) hy
          simpa [tailRequested] using hsmall hyR
        · intro p hp y hy
          simp only [demandParts, List.mem_cons, List.mem_map] at hp
          rcases hp with rfl | ⟨a, ha, rfl⟩
          · have hyP : y ∈ (RE.demand R hR).ordinary.smaller :=
              joinReqs_smaller_subset_part (tailRequested i π R) (demandParts BA RE R hR)
                (List.mem_cons_self) hy
            rcases hRe.refines with ⟨_, _, _, _, _, _, _, _, _, _, _, hsm, _⟩
            exact hsm hyP
          · have haR := bandChildKeys_mono i hLR.refines ha
            have hyP : y ∈ (childDemand BD a R).ordinary.smaller :=
              joinReqs_smaller_subset_part (tailRequested i π R) (demandParts BA RE R hR)
                (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, haR, rfl⟩)) hy
            rcases (childDemand_ge BD a hLR).refines with ⟨_, _, _, _, _, _, _, _, _, _, _, hsm, _⟩
            exact hsm hyP
      exact hsub hx
    · intro x hx
      have hsub : DR.ordinary.larger ⊆ DL.ordinary.larger := by
        refine joinReqs_larger_of_subset (tailRequested i π L) (demandParts BA RE L hL) ?_ ?_
        · intro y hy
          have hyR : y ∈ R.ordinary.larger := by
            simpa [tailRequested] using
              joinReqs_larger_subset_base (tailRequested i π R) (demandParts BA RE R hR) hy
          simpa [tailRequested] using hlarge hyR
        · intro p hp y hy
          simp only [demandParts, List.mem_cons, List.mem_map] at hp
          rcases hp with rfl | ⟨a, ha, rfl⟩
          · have hyP : y ∈ (RE.demand R hR).ordinary.larger :=
              joinReqs_larger_subset_part (tailRequested i π R) (demandParts BA RE R hR)
                (List.mem_cons_self) hy
            rcases hRe.refines with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlg, _⟩
            exact hlg hyP
          · have haR := bandChildKeys_mono i hLR.refines ha
            have hyP : y ∈ (childDemand BD a R).ordinary.larger :=
              joinReqs_larger_subset_part (tailRequested i π R) (demandParts BA RE R hR)
                (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, haR, rfl⟩)) hy
            rcases (childDemand_ge BD a hLR).refines with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlg, _⟩
            exact hlg hyP
      exact hsub hx
    · intro U hU
      simp only [bandDemand] at hU
      rw [joinReqs_mem_ordinaryDomainRequirements] at hU
      rcases hU with hU | ⟨p, hp, hU⟩
      · exact (joinReqs_mem_ordinaryDomainRequirements _ _ _).2
          (Or.inl (by simpa [tailRequested] using req_refines_ordinaryDomain hLR.refines U hU))
      · simp only [demandParts, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨a, ha, rfl⟩
        · exact (joinReqs_mem_ordinaryDomainRequirements _ _ _).2
            (Or.inr ⟨RE.demand R hR, List.mem_cons_self,
              req_refines_ordinaryDomain hRe.refines U hU⟩)
        · have haR := bandChildKeys_mono i hLR.refines ha
          exact (joinReqs_mem_ordinaryDomainRequirements _ _ _).2
            (Or.inr ⟨childDemand BD a R,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, haR, rfl⟩),
              req_refines_ordinaryDomain (childDemand_ge BD a hLR).refines U hU⟩)
  · calc
      DR.retainedJoins = R.retainedJoins := hRl.retainedJoins
      _ = L.retainedJoins := hLR.retainedJoins
      _ = DL.retainedJoins := hLl.retainedJoins.symm
  · intro w hw
    simp only [bandDemand] at hw
    rw [joinReqs_mem_derivatives] at hw
    rcases hw with hw | ⟨p, hp, hw⟩
    · have hwL : w ∈ L.derivatives := by simpa [tailRequested] using hw
      exact (joinReqs_mem_derivatives _ _ _).2
        (Or.inl (by simpa [tailRequested] using hLR.derivatives hwL))
    · simp only [demandParts, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨a, ha, rfl⟩
      · exact (joinReqs_mem_derivatives _ _ _).2
          (Or.inr ⟨RE.demand R hR, List.mem_cons_self, hRe.derivatives hw⟩)
      · have haR := bandChildKeys_mono i hLR.refines ha
        exact (joinReqs_mem_derivatives _ _ _).2
          (Or.inr ⟨childDemand BD a R,
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, haR, rfl⟩),
            (childDemand_ge BD a hLR).derivatives hw⟩)
  · funext j
    calc
      DR.maximumJoinEpsilon j = R.maximumJoinEpsilon j := congrFun hRl.maximumJoinEpsilon j
      _ = L.maximumJoinEpsilon j := congrFun hLR.maximumJoinEpsilon j
      _ = DL.maximumJoinEpsilon j := (congrFun hLl.maximumJoinEpsilon j).symm
  · calc
      DR.normalizations = R.normalizations := hRl.normalizations
      _ = L.normalizations := hLR.normalizations
      _ = DL.normalizations := hLl.normalizations.symm
  · calc
      DR.jetOrder = R.jetOrder := bandDemand_jet BA RE R hR
      _ = L.jetOrder := hLR.jetOrder
      _ = DL.jetOrder := (bandDemand_jet BA RE L hL).symm
  · calc
      DR.taylorOrder = R.taylorOrder := bandDemand_taylor BA RE R hR
      _ = L.taylorOrder := hLR.taylorOrder
      _ = DL.taylorOrder := (bandDemand_taylor BA RE L hL).symm
  · calc
      DR.backstep = R.backstep := hRl.backstep
      _ = L.backstep := hLR.backstep
      _ = DL.backstep := hLl.backstep.symm
  · calc
      DR.angularBufferPowers = R.angularBufferPowers := hRl.angularBufferPowers
      _ = L.angularBufferPowers := hLR.angularBufferPowers
      _ = DL.angularBufferPowers := hLl.angularBufferPowers.symm
  · calc
      DR.safeIntervalLength = R.safeIntervalLength := hRl.safeIntervalLength
      _ = L.safeIntervalLength := hLR.safeIntervalLength
      _ = DL.safeIntervalLength := hLl.safeIntervalLength.symm
  · calc
      DR.collarWindowConstant = R.collarWindowConstant := hRl.collarWindowConstant
      _ = L.collarWindowConstant := hLR.collarWindowConstant
      _ = DL.collarWindowConstant := hLl.collarWindowConstant.symm

/-- A request refining `Z` on each side refines `Z` on the union: the least-upper-bound
property of `unionReq`, componentwise. Source: 03-separation.tex:91–112; 04-calculus.tex:34–77. -/
private theorem unionReq_le {X Y Z : PacketRequest m n k b} (hX : X.Refines Z)
    (hY : Y.Refines Z) : (unionReq X Y).Refines Z := by
  obtain ⟨hXl, hXj, hXd, hXu, hXw, hXe, hXt, hXn, hXjet, hXtaylor, hXb, hXs, hXg, hXr⟩ := hX
  obtain ⟨hYl, hYj, hYd, hYu, hYw, hYe, hYt, hYn, hYjet, hYtaylor, hYb, hYs, hYg, hYr⟩ := hY
  refine ⟨Finset.union_subset hXl hYl, Finset.union_subset hXj hYj,
    Finset.union_subset hXd hYd, ?_, max_le hXw hYw, fun j => le_min (hXe j) (hYe j), ?_,
    Finset.union_subset hXn hYn, max_le hXjet hYjet, max_le hXtaylor hYtaylor,
    max_le hXb hYb, ?_, ?_, ?_⟩
  · intro u hu
    rw [unionReq_uses, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hXu u hu
    · exact hYu u hu
  · intro t ht
    rw [unionReq_transitions, List.mem_append] at ht
    rcases ht with ht | ht
    · exact hXt t ht
    · exact hYt t ht
  · intro x hx
    show x ∈ X.ordinary.smaller ∩ Y.ordinary.smaller
    exact Set.mem_inter (hXs hx) (hYs hx)
  · intro x hx
    show x ∈ X.ordinary.larger ∩ Y.ordinary.larger
    exact Set.mem_inter (hXg hx) (hYg hx)
  · intro U hU
    have hU' : U ∈ X.ordinaryDomainRequirements ++ Y.ordinaryDomainRequirements := hU
    rcases List.mem_append.mp hU' with hU'' | hU''
    · exact hXr U hU''
    · exact hYr U hU''

/-- A join of finitely many requests refines `Z` when its base and every part do.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77. -/
private theorem joinReqs_le (base : PacketRequest m n k b) (ps : List (PacketRequest m n k b))
    {Z : PacketRequest m n k b} (hbase : base.Refines Z) (hps : ∀ p ∈ ps, p.Refines Z) :
    (joinReqs base ps).Refines Z := by
  induction ps generalizing base with
  | nil =>
    rw [joinReqs_nil]
    exact hbase
  | cons p ps ih =>
    rw [joinReqs_cons]
    exact ih _ (unionReq_le hbase (hps p (List.mem_cons_self : p ∈ p :: ps)))
      (fun q hq => hps q (List.mem_cons_of_mem p hq))

/-- The part of a request carried by the child `a` is monotone in the request.
Source: 04-calculus.tex:101–127; 03-separation.tex:91–112. -/
private theorem childReq_refines (i : Fin m) (π : Space i.val) (a : ℝ) {L R : PacketRequest m n k b}
    (h : L.Refines R) : (childReq i π a L).Refines (childReq i π a R) := by
  obtain ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, htaylor, hb, hs, hg, hr⟩ := h
  refine ⟨?_, hj, hd, ?_, hw, he, ?_, hn, hjet, htaylor, hb, hs, hg, hr⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxL, hin⟩
    exact Finset.mem_filter.mpr ⟨hl hxL, hin⟩
  · intro u hu'
    rcases List.mem_filter.mp hu' with ⟨huL, hdec⟩
    exact List.mem_filter.mpr ⟨hu u huL, hdec⟩
  · intro t ht'
    rcases List.mem_filter.mp ht' with ⟨htL, hdec⟩
    exact List.mem_filter.mpr ⟨ht t htL, hdec⟩

/-- The requested tail request is monotone in the request: it adds the same two root labels.
Source: 04-calculus.tex:101–127. -/
private theorem tailRequested_refines_mono (i : Fin m) (π : Space i.val) {L R : PacketRequest m n k b}
    (h : L.Refines R) : (tailRequested i π L).Refines (tailRequested i π R) := by
  obtain ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, htaylor, hb, hs, hg, hr⟩ := h
  exact ⟨tailRequested_labels_subset hl i π, hj, hd, hu, hw, he, ht, hn, hjet, htaylor, hb, hs,
    hg, hr⟩

/-- The child demand of a band tail is monotone in the request.
Source: 04-calculus.tex:101–127,141–158. -/
private theorem childDemand_mono {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (a : ℝ) {L R : PacketRequest m n k b}
    (h : L.Refines R) : (childDemand BD a L).Refines (childDemand BD a R) := by
  unfold childDemand
  exact (BD.tail a).demand_mono _ _ (childReq_isPrefix i hi π a L)
    (childReq_isPrefix i hi π a R) (childReq_refines i π a h)

/- Proof sketch. `bandDemand BA RE R hR = joinReqs (tailRequested i π R) (demandParts BA RE R hR)` with
`demandParts = RE.demand R hR :: (bandChildKeys i R).map (fun a => childDemand BD a R)` and
`childDemand BD a R = (BD.tail a).demand (childReq i π a R) _`. Own sub-lemmas: `childReq_mono` (as
`childReq_ge`, with `Refines` in place of `GrowthExtension`), `bandChildKeys_mono` (`bandChildKeys i L ⊆
bandChildKeys i R`: the keys are read from the band-`i` transitions of the request, as in the list clause of
`bandDemand_ge`), `joinReqs_le` (a request refining the base and every part refines the join, from the least-upper-bound
property of this file's own `unionReq`, proved as `unionReq_le` in Pending/UnionReqLe.lean for RequestUnion's copy) and `joinReqs_refines_part`/`joinReqs_refines_base`. Then every part of `L` is refined by
the part of `R` with the same key (`RE.demand_mono`, `(BD.tail a).demand_mono` with `childReq_mono`), which the
join of `R` refines; the base by `tailRequested_mono`. Source: 04-calculus.tex:101–127,141–158. -/
/-- The demand of a band tail is monotone in the request.
Source: 04-calculus.tex:101–127,141–158; 03-separation.tex:91–112. -/
private theorem bandDemand_mono {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R)
    (hLR : L.Refines R) :
    (bandDemand BA RE L hL).Refines (bandDemand BA RE R hR) := by
  unfold bandDemand
  refine joinReqs_le _ _ ?_ ?_
  · exact req_refines_trans (tailRequested_refines_mono i π hLR)
      (joinReqs_refines_base (tailRequested i π R) (demandParts BA RE R hR))
  · intro p hp
    simp only [demandParts, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨a, ha, rfl⟩
    · exact req_refines_trans (RE.demand_mono L R hL hR hLR)
        (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR) List.mem_cons_self)
    · exact req_refines_trans (childDemand_mono (BD := BD) a hLR)
        (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, bandChildKeys_mono i hLR ha, rfl⟩)))

/- Proof sketch. `bandDemand BA RE R hR = joinReqs (tailRequested i π R) (demandParts BA RE R hR)`, the parts
`RE.demand R hR` and `childDemand BD a R = (BD.tail a).demand (childReq i π a R) _` for the keys `bandChildKeys i R`
(read from the band-`i` transitions of the request, below their budgets: item-local, finite, growing with the budget).
Take `X₀` from `RE.demand_itemFits` and `X_a` from `(BD.tail a).demand_itemFits`. Lists of an item `x`: `X₀`'s of `x`,
and for each key `a` that `x` generates (a band-`i` transition), the base lists (`ItemDomainLists.baseTransition`,
`baseLabel`, `baseUse` of `C` and `X_a`) of the items of `childReq i π a` generated by `x`; for a key that `x` makes new,
the base lists of every item of `childReq i π a` at `x` (the child request copies the request's items under the key).
Parts 1–3: a base item of the later join beyond the earlier one is one of a part with the same key (`RE`'s, or a child's
at a key of both requests) or of a new key's part; the parts' clauses 1–3 and the new key's lists give it. Part 2: the
join appends the parts' requirement lists (this file's `unionReq`). Part 4: the room of the join is the intersection of
the parts' rooms (`roomInter`); a point of the earlier join's larger box in `R.ordinary.larger` lies in every later part's
larger box by the parts' clauses 4 at the same key, and in a new key's part's box by the child's floor.
New key `a` (in `bandChildKeys i R`, not in `bandChildKeys i L`): put
`E₀ := { childReq i π a L with ordinaryDomainRequirements := [] }`. `L` has no item at key `a` (it would be in
`bandChildKeys i L`), so `childReq i π a L` has no labels, uses or transitions, and `E₀` also drops the ordinary
domain requirements that `childReq` keeps from `L`; so `E₀` is item-free over the child's roots
(`PacketRequest.ItemFree`, `rootPair`) with the room of `L`. `PrefixTailRequest` holds for `E₀` (same labels and
transitions as `childReq i π a L`, `childReq_isPrefix`), and `E₀.Refines (childReq i π a R)`: `E₀` refines
`childReq i π a L` (equal fields, empty requirements), then `childReq_refines` and `req_refines_trans`.
`(BD.tail a).demand_floor` at `E₀` (list `Lst_a`) and the child's `demand_itemFits` at `(E₀, childReq i π a R)`
give: the join's room within `V` lies in `(BD.tail a).demand E₀`'s room (`P.ordinary.larger ⊆
L.ordinary.larger = E₀.ordinary.larger` and `V`'s closure in `Lst_a`), hence in the new part's room (clause 4 at
`(E₀, childReq i π a R)`, its new items are those of `R` at key `a`, listed); the base items and requirements the
new part adds beyond `P` are added beyond `demand E₀` (clauses 1–3 there) or by `demand E₀` beyond `E₀` (`Lst_a`).
List, under each item of `R`
that generates key `a`, `Lst_a`, the base lists of the items of `childReq i π a` at it, and the roots' `C.labelDomains`. Source: 04-calculus.tex:101–127,141–158; Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/


/-! ## Item lists of a band demand

A band-`i` demand joins the requested tail, the root estimates and the child demands at the
band-`i` keys of the request. Its item lists are those of the root estimates at an item and those
of the child demand at the key that the item generates, together with the child's item-free floor.
Every listed domain is a neighbourhood of the germ point, and the list of a transition grows with
its budget.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/

/-- The band-`i` coordinate of a label beyond band `i`, if there is one. -/
private def bandFitKeyLabel (i : Fin m) (x : Bool × PacketLabel m) : Option ℝ :=
  if h : i.val < x.2.1.val then some (x.2.2 ⟨i.val, h⟩) else none

/-- The band-`i` coordinate of a transition beyond band `i`, if there is one. -/
private def bandFitKeyTrans (i : Fin m) (t : TransitionRequest m) : Option ℝ :=
  if h : i.val < t.band.val then some (t.prefixValues ⟨i.val, h⟩) else none

private theorem bandFitKeyLabel_some {i : Fin m} {x : Bool × PacketLabel m} {a : ℝ}
    (h : ∃ hh : i.val < x.2.1.val, x.2.2 ⟨i.val, hh⟩ = a) :
    bandFitKeyLabel i x = some a := by
  obtain ⟨hh, he⟩ := h
  unfold bandFitKeyLabel
  rw [dif_pos hh]
  exact congrArg some he

private theorem bandFitKeyTrans_some {i : Fin m} {t : TransitionRequest m} {a : ℝ}
    (h : ∃ hh : i.val < t.band.val, t.prefixValues ⟨i.val, hh⟩ = a) :
    bandFitKeyTrans i t = some a := by
  obtain ⟨hh, he⟩ := h
  unfold bandFitKeyTrans
  rw [dif_pos hh]
  exact congrArg some he

private theorem bandFitKeyUse_some {i : Fin m} {u : PacketDomainUse m} {a : ℝ}
    (main : u.backgroundNode = none) (h : ∃ hh : i.val < u.label.1.val, u.label.2 ⟨i.val, hh⟩ = a) :
    bandFitKeyUse i u = some a := by
  obtain ⟨hh, he⟩ := h
  unfold bandFitKeyUse
  rw [dif_pos ⟨main, hh⟩]
  exact congrArg some he

/-- The child lists that an item generating the key `a` carries. -/
private def bandFitBlockTrans (C : PacketCore Tag F n b) (Xs : ℝ → ItemDomainLists m n b)
    (Lsts : ℝ → List (Set (ComplexSpace n))) (i : Fin m) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  match bandFitKeyTrans i t with
  | some a => (Xs a).baseTransition C t ++ Lsts a
  | none => []

private def bandFitBlockLabel (C : PacketCore Tag F n b) (Xs : ℝ → ItemDomainLists m n b)
    (Lsts : ℝ → List (Set (ComplexSpace n))) (i : Fin m) (x : Bool × PacketLabel m) :
    List (Set (ComplexSpace n)) :=
  match bandFitKeyLabel i x with
  | some a => (Xs a).baseLabel C x ++ Lsts a
  | none => []

private def bandFitBlockUse (C : PacketCore Tag F n b) (Xs : ℝ → ItemDomainLists m n b)
    (Lsts : ℝ → List (Set (ComplexSpace n))) (i : Fin m) (u : PacketDomainUse m) :
    List (Set (ComplexSpace n)) :=
  match bandFitKeyUse i u with
  | some a => (Xs a).baseUse C u ++ Lsts a
  | none => []

private theorem bandFitBlockTrans_some (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (i : Fin m) (t : TransitionRequest m) (a : ℝ) (hk : bandFitKeyTrans i t = some a) :
    bandFitBlockTrans C Xs Lsts i t = (Xs a).baseTransition C t ++ Lsts a := by
  unfold bandFitBlockTrans
  rw [hk]

private theorem bandFitBlockTrans_none (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (i : Fin m) (t : TransitionRequest m) (hk : bandFitKeyTrans i t = none) :
    bandFitBlockTrans C Xs Lsts i t = [] := by
  unfold bandFitBlockTrans
  rw [hk]

private theorem bandFitBlockLabel_some (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (i : Fin m) (x : Bool × PacketLabel m) (a : ℝ) (hk : bandFitKeyLabel i x = some a) :
    bandFitBlockLabel C Xs Lsts i x = (Xs a).baseLabel C x ++ Lsts a := by
  unfold bandFitBlockLabel
  rw [hk]

private theorem bandFitBlockLabel_none (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (i : Fin m) (x : Bool × PacketLabel m) (hk : bandFitKeyLabel i x = none) :
    bandFitBlockLabel C Xs Lsts i x = [] := by
  unfold bandFitBlockLabel
  rw [hk]

private theorem bandFitBlockUse_some (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (i : Fin m) (u : PacketDomainUse m) (a : ℝ) (hk : bandFitKeyUse i u = some a) :
    bandFitBlockUse C Xs Lsts i u = (Xs a).baseUse C u ++ Lsts a := by
  unfold bandFitBlockUse
  rw [hk]

private theorem bandFitBlockUse_none (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (i : Fin m) (u : PacketDomainUse m) (hk : bandFitKeyUse i u = none) :
    bandFitBlockUse C Xs Lsts i u = [] := by
  unfold bandFitBlockUse
  rw [hk]

private theorem bandFit_mem_blockTrans (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    {i : Fin m} {t : TransitionRequest m} {a : ℝ} (hk : bandFitKeyTrans i t = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ (Xs a).baseTransition C t) :
    U ∈ bandFitBlockTrans C Xs Lsts i t := by
  rw [bandFitBlockTrans_some C Xs Lsts i t a hk]
  exact List.mem_append_left _ hU

private theorem bandFit_mem_blockTrans_floor (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    {i : Fin m} {t : TransitionRequest m} {a : ℝ} (hk : bandFitKeyTrans i t = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ Lsts a) : U ∈ bandFitBlockTrans C Xs Lsts i t := by
  rw [bandFitBlockTrans_some C Xs Lsts i t a hk]
  exact List.mem_append_right _ hU

private theorem bandFit_mem_blockLabel (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    {i : Fin m} {x : Bool × PacketLabel m} {a : ℝ} (hk : bandFitKeyLabel i x = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ (Xs a).baseLabel C x) :
    U ∈ bandFitBlockLabel C Xs Lsts i x := by
  rw [bandFitBlockLabel_some C Xs Lsts i x a hk]
  exact List.mem_append_left _ hU

private theorem bandFit_mem_blockLabel_floor (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    {i : Fin m} {x : Bool × PacketLabel m} {a : ℝ} (hk : bandFitKeyLabel i x = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ Lsts a) : U ∈ bandFitBlockLabel C Xs Lsts i x := by
  rw [bandFitBlockLabel_some C Xs Lsts i x a hk]
  exact List.mem_append_right _ hU

private theorem bandFit_mem_blockUse (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    {i : Fin m} {u : PacketDomainUse m} {a : ℝ} (hk : bandFitKeyUse i u = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ (Xs a).baseUse C u) :
    U ∈ bandFitBlockUse C Xs Lsts i u := by
  rw [bandFitBlockUse_some C Xs Lsts i u a hk]
  exact List.mem_append_left _ hU

private theorem bandFit_mem_blockUse_floor (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    {i : Fin m} {u : PacketDomainUse m} {a : ℝ} (hk : bandFitKeyUse i u = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ Lsts a) : U ∈ bandFitBlockUse C Xs Lsts i u := by
  rw [bandFitBlockUse_some C Xs Lsts i u a hk]
  exact List.mem_append_right _ hU

/-- Neighbourhoods of the germ point from a coefficient domain. -/
private theorem bandFit_coeff_nhds {c : ComplexOrdinaryGerm b} (o : OrdinaryCoefficient n b c) :
    o.domain ∈ nhds (fun j => (b j : ℂ)) :=
  o.domain_open.mem_nhds o.contains_germ

private theorem bandFit_labelTerminal_nhds (C : PacketCore Tag F n b) (x : Bool × PacketLabel m)
    {U : Set (ComplexSpace n)} (hU : U ∈ PacketRequest.labelTerminalDomains C x) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold PacketRequest.labelTerminalDomains at hU
  split_ifs at hU with hx
  · rw [List.mem_singleton] at hU
    subst hU
    exact bandFit_coeff_nhds _
  · simp at hU


/-- Children of one node strictly below a bound form a finite set. -/
private theorem bandFit_children_strictly_below_finite
    (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (T.children sign j α ∩ Set.Iio M).Finite :=
  (T.children_left_finite sign j α M).subset fun _ ha => ⟨ha.1, Set.mem_Iic_of_Iio ha.2⟩

/-- Coefficient domains of the terminal children of one node, strictly below a bound. -/
private theorem bandFit_terminalChildDomains_finite (C : PacketCore Tag F n b)
    (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (⋃ a ∈ T.children sign j α ∩ Set.Iio M,
      if h : (PacketLabel.child j α a).1 = Fin.last m then
        {(C.coefficient sign ((PacketLabel.child j α a).terminalExponent h)).domain}
      else
        ∅).Finite :=
  (bandFit_children_strictly_below_finite T sign j α M).biUnion fun a _ => by
    by_cases h : (PacketLabel.child j α a).1 = Fin.last m
    · rw [dite_eq_left h]
      exact Set.finite_singleton _
    · rw [dite_eq_right h]
      exact Set.finite_empty

/-- Terminal coefficient domains of the zero-prefix children of every background tree,
strictly below a bound. -/
private theorem bandFit_backgroundWindowDomains_finite (C : PacketCore Tag F n b) (M : ℝ) :
    (⋃ (sign : Bool) (j : Fin m) (l : Fin m),
      ⋃ a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∩ Set.Iio M,
        if h : (PacketLabel.child j 0 a).1 = Fin.last m then
          {(C.coefficient sign ((PacketLabel.child j 0 a).terminalExponent h)).domain}
        else
          ∅).Finite := by
  refine Set.finite_iUnion fun sign => ?_
  refine Set.finite_iUnion fun j => ?_
  refine Set.finite_iUnion fun l => ?_
  exact bandFit_terminalChildDomains_finite C (C.backgroundAtlas l).tree sign j 0 M

/-- The terminal coefficient domains of the window of a transition form a finite set.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
private theorem bandFit_window_finite (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (a : ℝ), a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) ∧
      U = (C.coefficient sign (α.terminalExponent hα)).domain}.Finite := by
  have hprim :=
    bandFit_terminalChildDomains_finite C C.tree t.sign t.band t.prefixValues (max 0 t.budget + 1)
  have hbg := bandFit_backgroundWindowDomains_finite C (max 0 t.budget + 1)
  refine (hprim.union hbg).subset ?_
  intro U hU
  obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := hU
  rcases hcase with ⟨hsign, hmem, rfl⟩ | ⟨j, l, hmem, rfl⟩
  · subst hsign
    exact Or.inl (Set.mem_biUnion ⟨hmem, ha⟩ (by
      rw [dite_eq_left hα]
      exact Set.mem_singleton _))
  · exact Or.inr (Set.mem_iUnion_of_mem sign (Set.mem_iUnion_of_mem j
      (Set.mem_iUnion_of_mem l (Set.mem_biUnion ⟨hmem, ha⟩ (by
        rw [dite_eq_left hα]
        exact Set.mem_singleton _)))))

private theorem bandFit_window_mem (C : PacketCore Tag F n b) (t : TransitionRequest m)
    {U : Set (ComplexSpace n)} :
    U ∈ PacketRequest.transitionWindowDomains C t ↔
      ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m) (a : ℝ),
        a < max 0 t.budget + 1 ∧
        ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
            α = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
            α = PacketLabel.child j 0 a) ∧
        U = (C.coefficient sign (α.terminalExponent hα)).domain := by
  unfold PacketRequest.transitionWindowDomains
  rw [dite_eq_left (bandFit_window_finite C t), Finset.mem_toList,
    Set.Finite.mem_toFinset, Set.mem_setOf_eq]

private theorem bandFit_window_nhds (C : PacketCore Tag F n b) (t : TransitionRequest m)
    {U : Set (ComplexSpace n)} (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  obtain ⟨sign, α, hα, a, -, -, rfl⟩ := (bandFit_window_mem C t).mp hU
  exact bandFit_coeff_nhds _

private theorem bandFit_window_mono (C : PacketCore Tag F n b) (t : TransitionRequest m) {B : ℝ}
    (hB : t.budget ≤ B) {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ PacketRequest.transitionWindowDomains C { t with budget := B } := by
  obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := (bandFit_window_mem C t).mp hU
  refine (bandFit_window_mem C { t with budget := B }).mpr ⟨sign, α, hα, a, ?_, hcase, rfl⟩
  have hm : max 0 t.budget ≤ max 0 B := max_le_max (le_refl (0:ℝ)) hB
  show a < max 0 B + 1
  linarith

private theorem bandFit_baseTransition_mono (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {U : Set (ComplexSpace n)}
    (hU : U ∈ Y.baseTransition C t) : U ∈ Y.baseTransition C { t with budget := B } := by
  unfold ItemDomainLists.baseTransition at hU ⊢
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact List.mem_append_left _ (List.mem_append_left _ (bandFit_window_mono C t hB h'))
    · exact List.mem_append_left _ (List.mem_append_right _
        (C.transitionDomains_budget t B U hB h'))
  · exact List.mem_append_right _ (Y.transition_budget t B U hB h)

private theorem bandFit_baseTransition_nhds (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (t : TransitionRequest m) {U : Set (ComplexSpace n)} (hU : U ∈ Y.baseTransition C t) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseTransition at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact bandFit_window_nhds C t h'
    · exact C.transitionDomains_nhds t U h'
  · exact Y.transition_nhds t U h

private theorem bandFit_baseLabel_nhds (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)} (hU : U ∈ Y.baseLabel C x) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseLabel at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact bandFit_labelTerminal_nhds C x h'
    · exact C.labelDomains_nhds x U h'
  · exact Y.label_nhds x U h

private theorem bandFit_baseUse_nhds (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)} (hU : U ∈ Y.baseUse C u) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseUse at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact bandFit_labelTerminal_nhds C (u.sign, u.label) h'
    · exact C.useDomains_nhds u U h'
  · exact Y.use_nhds u U h

private theorem bandFit_blockTrans_nhds (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (i : Fin m) (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (hU : U ∈ bandFitBlockTrans C Xs Lsts i t) : U ∈ nhds (fun j => (b j : ℂ)) := by
  cases hk : bandFitKeyTrans i t with
  | none =>
    rw [bandFitBlockTrans_none C Xs Lsts i t hk] at hU
    exact absurd hU (List.not_mem_nil)
  | some a =>
    rw [bandFitBlockTrans_some C Xs Lsts i t a hk] at hU
    rcases List.mem_append.mp hU with h | h
    · exact bandFit_baseTransition_nhds C (Xs a) t h
    · exact hLsts a U h

private theorem bandFit_blockLabel_nhds (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (i : Fin m) (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (hU : U ∈ bandFitBlockLabel C Xs Lsts i x) : U ∈ nhds (fun j => (b j : ℂ)) := by
  cases hk : bandFitKeyLabel i x with
  | none =>
    rw [bandFitBlockLabel_none C Xs Lsts i x hk] at hU
    exact absurd hU (List.not_mem_nil)
  | some a =>
    rw [bandFitBlockLabel_some C Xs Lsts i x a hk] at hU
    rcases List.mem_append.mp hU with h | h
    · exact bandFit_baseLabel_nhds C (Xs a) x h
    · exact hLsts a U h

private theorem bandFit_blockUse_nhds (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (i : Fin m) (u : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (hU : U ∈ bandFitBlockUse C Xs Lsts i u) : U ∈ nhds (fun j => (b j : ℂ)) := by
  cases hk : bandFitKeyUse i u with
  | none =>
    rw [bandFitBlockUse_none C Xs Lsts i u hk] at hU
    exact absurd hU (List.not_mem_nil)
  | some a =>
    rw [bandFitBlockUse_some C Xs Lsts i u a hk] at hU
    rcases List.mem_append.mp hU with h | h
    · exact bandFit_baseUse_nhds C (Xs a) u h
    · exact hLsts a U h

private theorem bandFit_blockTrans_budget (C : PacketCore Tag F n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (i : Fin m) (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B)
    {U : Set (ComplexSpace n)} (hU : U ∈ bandFitBlockTrans C Xs Lsts i t) :
    U ∈ bandFitBlockTrans C Xs Lsts i { t with budget := B } := by
  cases hk : bandFitKeyTrans i t with
  | none =>
    rw [bandFitBlockTrans_none C Xs Lsts i t hk] at hU
    exact absurd hU (List.not_mem_nil)
  | some a =>
    rw [bandFitBlockTrans_some C Xs Lsts i t a hk] at hU
    have hk' : bandFitKeyTrans i { t with budget := B } = some a := hk
    rw [bandFitBlockTrans_some C Xs Lsts i { t with budget := B } a hk']
    rcases List.mem_append.mp hU with h | h
    · exact List.mem_append_left _ (bandFit_baseTransition_mono C (Xs a) t hB h)
    · exact List.mem_append_right _ h

/-- The item lists of the band-`i` demand: those of the root estimates at an item, and at the
key that the item generates, those of the child demand, the child's item-free floor and the
child's listed neighbourhoods. -/
private def bandFitLists (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) : ItemDomainLists m n b where
  transition := fun t => X₀.transition t ++ bandFitBlockTrans C Xs Lsts i t
  label := fun x => X₀.label x ++ bandFitBlockLabel C Xs Lsts i x
  use := fun u => X₀.use u ++ bandFitBlockUse C Xs Lsts i u
  transition_nhds := fun t U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X₀.transition_nhds t U h
    · exact bandFit_blockTrans_nhds C Xs Lsts hLsts i t h
  label_nhds := fun x U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X₀.label_nhds x U h
    · exact bandFit_blockLabel_nhds C Xs Lsts hLsts i x h
  use_nhds := fun u U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X₀.use_nhds u U h
    · exact bandFit_blockUse_nhds C Xs Lsts hLsts i u h
  transition_open := fun t U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X₀.transition_open t U h
    · cases hk : bandFitKeyTrans i t with
      | none =>
        rw [bandFitBlockTrans_none C Xs Lsts i t hk] at h
        exact absurd h List.not_mem_nil
      | some a =>
        rw [bandFitBlockTrans_some C Xs Lsts i t a hk] at h
        rcases List.mem_append.mp h with h | h
        · exact ItemDomainLists.baseTransition_open C (Xs a) t U h
        · exact hLstsOpen a U h
  label_open := fun x U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X₀.label_open x U h
    · cases hk : bandFitKeyLabel i x with
      | none =>
        rw [bandFitBlockLabel_none C Xs Lsts i x hk] at h
        exact absurd h List.not_mem_nil
      | some a =>
        rw [bandFitBlockLabel_some C Xs Lsts i x a hk] at h
        rcases List.mem_append.mp h with h | h
        · exact ItemDomainLists.baseLabel_open C (Xs a) x U h
        · exact hLstsOpen a U h
  use_open := fun u U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X₀.use_open u U h
    · cases hk : bandFitKeyUse i u with
      | none =>
        rw [bandFitBlockUse_none C Xs Lsts i u hk] at h
        exact absurd h List.not_mem_nil
      | some a =>
        rw [bandFitBlockUse_some C Xs Lsts i u a hk] at h
        rcases List.mem_append.mp h with h | h
        · exact ItemDomainLists.baseUse_open C (Xs a) u U h
        · exact hLstsOpen a U h
  transition_budget := fun t B U hB hU => by
    rcases List.mem_append.mp hU with h | h
    · exact List.mem_append_left _ (X₀.transition_budget t B U hB h)
    · exact List.mem_append_right _ (bandFit_blockTrans_budget C Xs Lsts i t hB h)

/-! ## Base lists of the band demand's parts

The base lists of the big list at an item are those of the root estimates at it, those of the
child demand at the key it generates, and the child's item-free floor at that key.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/

private theorem bandFit_mem_baseTransition_empty (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (hU : U ∈ (ItemDomainLists.empty).baseTransition C t) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseTransition C t := by
  have hU' : U ∈ PacketRequest.transitionWindowDomains C t ++ C.transitionDomains t := by
    simpa [ItemDomainLists.empty, ItemDomainLists.baseTransition] using hU
  unfold ItemDomainLists.baseTransition
  exact List.mem_append_left _ hU'

private theorem bandFit_mem_baseLabel_empty (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (hU : U ∈ (ItemDomainLists.empty).baseLabel C x) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseLabel C x := by
  have hU' : U ∈ PacketRequest.labelTerminalDomains C x ++ C.labelDomains x := by
    simpa [ItemDomainLists.empty, ItemDomainLists.baseLabel] using hU
  unfold ItemDomainLists.baseLabel
  exact List.mem_append_left _ hU'

private theorem bandFit_mem_baseUse_empty (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (u : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (hU : U ∈ (ItemDomainLists.empty).baseUse C u) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseUse C u := by
  have hU' : U ∈ PacketRequest.labelTerminalDomains C (u.sign, u.label) ++ C.useDomains u := by
    simpa [ItemDomainLists.empty, ItemDomainLists.baseUse] using hU
  unfold ItemDomainLists.baseUse
  exact List.mem_append_left _ hU'

private theorem bandFit_mem_baseTransition_X₀ (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (hU : U ∈ X₀.baseTransition C t) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseTransition C t := by
  unfold ItemDomainLists.baseTransition at hU ⊢
  rcases List.mem_append.mp hU with h | h
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ ?_
    show U ∈ X₀.transition t ++ bandFitBlockTrans C Xs Lsts i t
    exact List.mem_append_left _ h

private theorem bandFit_mem_baseLabel_X₀ (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (hU : U ∈ X₀.baseLabel C x) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseLabel C x := by
  unfold ItemDomainLists.baseLabel at hU ⊢
  rcases List.mem_append.mp hU with h | h
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ ?_
    show U ∈ X₀.label x ++ bandFitBlockLabel C Xs Lsts i x
    exact List.mem_append_left _ h

private theorem bandFit_mem_baseUse_X₀ (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (u : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (hU : U ∈ X₀.baseUse C u) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseUse C u := by
  unfold ItemDomainLists.baseUse at hU ⊢
  rcases List.mem_append.mp hU with h | h
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ ?_
    show U ∈ X₀.use u ++ bandFitBlockUse C Xs Lsts i u
    exact List.mem_append_left _ h

private theorem bandFit_mem_baseTransition_child (C : PacketCore Tag F n b)
    (X₀ : ItemDomainLists m n b) (Xs : ℝ → ItemDomainLists m n b)
    (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (t : TransitionRequest m) {a : ℝ} (hk : bandFitKeyTrans i t = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ (Xs a).baseTransition C t) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  refine List.mem_append_right _ ?_
  show U ∈ X₀.transition t ++ bandFitBlockTrans C Xs Lsts i t
  exact List.mem_append_right _ (bandFit_mem_blockTrans C Xs Lsts hk hU)

private theorem bandFit_mem_baseLabel_child (C : PacketCore Tag F n b)
    (X₀ : ItemDomainLists m n b) (Xs : ℝ → ItemDomainLists m n b)
    (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (x : Bool × PacketLabel m) {a : ℝ} (hk : bandFitKeyLabel i x = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ (Xs a).baseLabel C x) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  refine List.mem_append_right _ ?_
  show U ∈ X₀.label x ++ bandFitBlockLabel C Xs Lsts i x
  exact List.mem_append_right _ (bandFit_mem_blockLabel C Xs Lsts hk hU)

private theorem bandFit_mem_baseUse_child (C : PacketCore Tag F n b)
    (X₀ : ItemDomainLists m n b) (Xs : ℝ → ItemDomainLists m n b)
    (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (u : PacketDomainUse m) {a : ℝ} (hk : bandFitKeyUse i u = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ (Xs a).baseUse C u) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseUse C u := by
  unfold ItemDomainLists.baseUse
  refine List.mem_append_right _ ?_
  show U ∈ X₀.use u ++ bandFitBlockUse C Xs Lsts i u
  exact List.mem_append_right _ (bandFit_mem_blockUse C Xs Lsts hk hU)

private theorem bandFit_mem_baseTransition_floor (C : PacketCore Tag F n b)
    (X₀ : ItemDomainLists m n b) (Xs : ℝ → ItemDomainLists m n b)
    (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (t : TransitionRequest m) {a : ℝ} (hk : bandFitKeyTrans i t = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ Lsts a) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  refine List.mem_append_right _ ?_
  show U ∈ X₀.transition t ++ bandFitBlockTrans C Xs Lsts i t
  exact List.mem_append_right _ (bandFit_mem_blockTrans_floor C Xs Lsts hk hU)

private theorem bandFit_mem_baseLabel_floor (C : PacketCore Tag F n b)
    (X₀ : ItemDomainLists m n b) (Xs : ℝ → ItemDomainLists m n b)
    (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (x : Bool × PacketLabel m) {a : ℝ} (hk : bandFitKeyLabel i x = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ Lsts a) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  refine List.mem_append_right _ ?_
  show U ∈ X₀.label x ++ bandFitBlockLabel C Xs Lsts i x
  exact List.mem_append_right _ (bandFit_mem_blockLabel_floor C Xs Lsts hk hU)

private theorem bandFit_mem_baseUse_floor (C : PacketCore Tag F n b)
    (X₀ : ItemDomainLists m n b) (Xs : ℝ → ItemDomainLists m n b)
    (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (u : PacketDomainUse m) {a : ℝ} (hk : bandFitKeyUse i u = some a)
    {U : Set (ComplexSpace n)} (hU : U ∈ Lsts a) :
    U ∈ (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i).baseUse C u := by
  unfold ItemDomainLists.baseUse
  refine List.mem_append_right _ ?_
  show U ∈ X₀.use u ++ bandFitBlockUse C Xs Lsts i u
  exact List.mem_append_right _ (bandFit_mem_blockUse_floor C Xs Lsts hk hU)

private theorem terminal_mem_baseLabel (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.labelTerminalDomains C x) : U ∈ Y.baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem transitionDomains_mem_baseTransition (C : PacketCore Tag F n b)
    (Y : ItemDomainLists m n b) (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (h : U ∈ C.transitionDomains t) : U ∈ Y.baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem labelDomains_mem_baseLabel (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)} (h : U ∈ C.labelDomains x) :
    U ∈ Y.baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem useDomains_mem_baseUse (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)} (h : U ∈ C.useDomains u) :
    U ∈ Y.baseUse C u := by
  unfold ItemDomainLists.baseUse
  exact List.mem_append_left _ (List.mem_append_right _ h)

/-- The base domains of the root estimates are base domains of the big list. -/
private theorem bandFit_newBase_X₀ (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) {L R : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewBaseItemDomain C X₀ L R U) :
    PacketRequest.NewBaseItemDomain C (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i) L R U := by
  rcases hU with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
  · exact Or.inl ⟨t, ht, hnot, bandFit_mem_baseTransition_X₀ C X₀ Xs Lsts hLsts hLstsOpen i t hU⟩
  · exact Or.inr (Or.inl ⟨x, hx, hnot, bandFit_mem_baseLabel_X₀ C X₀ Xs Lsts hLsts hLstsOpen i x hU⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hnot, bandFit_mem_baseUse_X₀ C X₀ Xs Lsts hLsts hLstsOpen i u hU⟩)

/-- A demand that fits item by item on the smaller lists fits on the bigger ones. -/
private theorem DemandItemFits_of_newBase {C : PacketCore Tag F n b} {X Y : ItemDomainLists m n b}
    {L R P P' : PacketRequest m n k b}
    (hXY : ∀ (U : Set (ComplexSpace n)),
      PacketRequest.NewBaseItemDomain C Y L R U → PacketRequest.NewBaseItemDomain C X L R U)
    (h : DemandItemFits C Y L R P P') : DemandItemFits C X L R P P' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun sign α hα hN => hXY _ (h1 sign α hα hN),
    fun U hU hUP hUR => hXY _ (h2 U hU hUP hUR),
    fun U hU => hXY _ (h3 U hU),
    fun V W hV hW hWV hcl => h4 V W hV hW hWV (fun U hU => hcl U (hXY U hU))⟩

/-- The child's part of a band-`i` request with the ordinary domain requirements dropped: an
item-free request over the child's roots when the request has no item at that key. -/
private def bandFreeChild (i : Fin m) (π : Space i.val) (L : PacketRequest m n k b) (a : ℝ) :
    PacketRequest m n k b :=
  { childReq i π a L with ordinaryDomainRequirements := [] }

private theorem bandFreeChild_labels (i : Fin m) (π : Space i.val) (L : PacketRequest m n k b)
    (a : ℝ) : (bandFreeChild i π L a).labels = (childReq i π a L).labels := rfl

private theorem bandFreeChild_uses (i : Fin m) (π : Space i.val) (L : PacketRequest m n k b)
    (a : ℝ) : (bandFreeChild i π L a).domainUses = (childReq i π a L).domainUses := rfl

private theorem bandFreeChild_transitions (i : Fin m) (π : Space i.val)
    (L : PacketRequest m n k b) (a : ℝ) :
    (bandFreeChild i π L a).transitions = (childReq i π a L).transitions := rfl

private theorem bandFreeChild_requirements (i : Fin m) (π : Space i.val)
    (L : PacketRequest m n k b) (a : ℝ) :
    (bandFreeChild i π L a).ordinaryDomainRequirements = [] := rfl

private theorem bandFreeChild_room (i : Fin m) (π : Space i.val) (L : PacketRequest m n k b)
    (a : ℝ) : (bandFreeChild i π L a).ordinary = L.ordinary := rfl

private theorem bandFreeChild_isPrefix (i : Fin m) (hi : i.val + 1 < m) (π : Space i.val) (a : ℝ)
    (L : PacketRequest m n k b) :
    PrefixTailRequest ⟨i.val + 1, hi⟩ (Fin.snoc π a) (bandFreeChild i π L a) :=
  childReq_isPrefix i hi π a L

private theorem bandFreeChild_isPrefixBand (i : Fin m) (π : Space i.val)
    (L : PacketRequest m n k b) (a : ℝ) : PrefixTailRequest i π (bandFreeChild i π L a) := by
  refine ⟨?_, ?_⟩
  · intro sign α hα
    rw [bandFreeChild_labels] at hα
    obtain ⟨hlt, _⟩ := (Finset.mem_filter.mp hα).2
    exact Nat.le_of_lt hlt
  · intro t ht
    rw [bandFreeChild_transitions] at ht
    obtain ⟨hband, hπ, _⟩ := of_decide_eq_true (List.mem_filter.mp ht).2
    refine ⟨(Fin.le_def).mpr (Nat.le_of_lt hband), ?_⟩
    intro l hl
    exact hπ ⟨l.val, hl⟩

private theorem bandFreeChild_labels_empty {i : Fin m} {π : Space i.val}
    {L : PacketRequest m n k b} {a : ℝ} (ha : a ∉ bandChildKeys i L) :
    (bandFreeChild i π L a).labels = ∅ := by
  rw [bandFreeChild_labels, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxL, hin⟩ := Finset.mem_filter.mp hx
  obtain ⟨hlt, _, he⟩ := hin
  exact ha ((bandChildKeys_mem_iff i L a).mpr (Or.inl ⟨x.1, x.2, hxL, hlt, he⟩))

private theorem bandFreeChild_uses_nil {i : Fin m} {π : Space i.val}
    {L : PacketRequest m n k b} {a : ℝ} (ha : a ∉ bandChildKeys i L) :
    (bandFreeChild i π L a).domainUses = [] := by
  rw [bandFreeChild_uses]
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro u hu
  obtain ⟨huL, hdec⟩ := List.mem_filter.mp hu
  obtain ⟨main, hlt, _, he⟩ := of_decide_eq_true hdec
  exact ha ((bandChildKeys_mem_iff i L a).mpr (Or.inr (Or.inr ⟨u, huL, main, hlt, he⟩)))

private theorem bandFreeChild_transitions_nil {i : Fin m} {π : Space i.val}
    {L : PacketRequest m n k b} {a : ℝ} (ha : a ∉ bandChildKeys i L) :
    (bandFreeChild i π L a).transitions = [] := by
  rw [bandFreeChild_transitions]
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro t ht
  obtain ⟨htL, hdec⟩ := List.mem_filter.mp ht
  obtain ⟨hband, _, hcoord⟩ := of_decide_eq_true hdec
  exact ha ((bandChildKeys_mem_iff i L a).mpr (Or.inr (Or.inl ⟨t, htL, hband, hcoord⟩)))

private theorem bandFreeChild_itemFree {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val}
    {L : PacketRequest m n k b} {a : ℝ} (ha : a ∉ bandChildKeys i L) :
    (bandFreeChild i π L a).ItemFree (PacketRequest.rootPair ⟨i.val + 1, hi⟩ (Fin.snoc π a)) := by
  refine ⟨?_, bandFreeChild_uses_nil ha, bandFreeChild_transitions_nil ha,
    bandFreeChild_requirements i π L a⟩
  rw [bandFreeChild_labels_empty ha]
  exact Finset.empty_subset _

private theorem bandFreeChild_refines {L R : PacketRequest m n k b} (hLR : L.Refines R)
    (i : Fin m) (π : Space i.val) (a : ℝ) :
    (bandFreeChild i π L a).Refines (childReq i π a R) := by
  obtain ⟨hlab, hj, hd, huse, hw, he, htr, hn, hjet, htay, hbk, hsm, hlg, hreq⟩ := hLR
  refine ⟨?_, hj, hd, ?_, hw, he, ?_, hn, hjet, htay, hbk, hsm, hlg,
    fun U hU => absurd hU (by rw [bandFreeChild_requirements]; exact List.not_mem_nil)⟩
  · intro x hx
    obtain ⟨hxL, hin⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hlab hxL, hin⟩
  · intro u hu
    obtain ⟨huL, hdec⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨huse u huL, hdec⟩
  · intro t ht
    obtain ⟨htL, hdec⟩ := List.mem_filter.mp ht
    exact List.mem_filter.mpr ⟨htr t htL, hdec⟩

/-- The child's demand at a band-`i` key of a request without items there: the demand of the
item-free child request. -/
private def bandFreeDemand {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (L : PacketRequest m n k b) (a : ℝ) :
    PacketRequest m n k b :=
  (BD.tail a).demand (bandFreeChild i π L a) (bandFreeChild_isPrefix i hi π a L)

/-- An item of the child's part of a later request that the earlier child's part lacks is an item
that the later request adds. -/
private theorem bandFit_newBase_childOld (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (π : Space i.val) {L R : PacketRequest m n k b} {a : ℝ}
    {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewBaseItemDomain C (Xs a) (childReq i π a L) (childReq i π a R) U) :
    PacketRequest.NewBaseItemDomain C (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i) L R U := by
  rcases hU with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
  · obtain ⟨htR, hdec⟩ := List.mem_filter.mp ht
    obtain ⟨hband, _, hcoord⟩ := of_decide_eq_true hdec
    have hk := bandFitKeyTrans_some (i := i) (t := t) (a := a) ⟨hband, hcoord⟩
    refine Or.inl ⟨t, htR, ?_, bandFit_mem_baseTransition_child C X₀ Xs Lsts hLsts hLstsOpen i t hk hU⟩
    intro hL'
    exact hnot (List.mem_filter.mpr ⟨hL', by simp [of_decide_eq_true hdec]⟩)
  · obtain ⟨hxR, hin⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlt, he⟩ : ∃ h : i.val < x.2.1.val, x.2.2 ⟨i.val, h⟩ = a := ⟨hin.1, hin.2.2⟩
    have hk := bandFitKeyLabel_some (i := i) (x := x) (a := a) ⟨hlt, he⟩
    refine Or.inr (Or.inl ⟨x, hxR, ?_, bandFit_mem_baseLabel_child C X₀ Xs Lsts hLsts hLstsOpen i x hk hU⟩)
    intro hL'
    exact hnot (Finset.mem_filter.mpr ⟨hL', hin⟩)
  · obtain ⟨huR, hdec⟩ := List.mem_filter.mp hu
    obtain ⟨main, hlt, _, he⟩ := of_decide_eq_true hdec
    have hk := bandFitKeyUse_some (i := i) (u := u) (a := a) main ⟨hlt, he⟩
    refine Or.inr (Or.inr ⟨u, huR, ?_, bandFit_mem_baseUse_child C X₀ Xs Lsts hLsts hLstsOpen i u hk hU⟩)
    intro hL'
    exact hnot (List.mem_filter.mpr ⟨hL', by simp [of_decide_eq_true hdec]⟩)

/-- An item of the child's demand at a key that the earlier request lacks altogether is an item
that the later request adds. -/
private theorem bandFit_newBase_childNew (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) (hi : i.val + 1 < m) (π : Space i.val) {L R : PacketRequest m n k b} {a : ℝ}
    {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewBaseItemDomain C (Xs a) (bandFreeChild i π L a)
      (childReq i π a R) U) :
    PacketRequest.NewBaseItemDomain C (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i) L R U := by
  rcases hU with ⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩
  · obtain ⟨htR, hdec⟩ := List.mem_filter.mp ht
    obtain ⟨hband, _, hcoord⟩ := of_decide_eq_true hdec
    have hk := bandFitKeyTrans_some (i := i) (t := t) (a := a) ⟨hband, hcoord⟩
    refine Or.inl ⟨t, htR, ?_, bandFit_mem_baseTransition_child C X₀ Xs Lsts hLsts hLstsOpen i t hk hU⟩
    intro hL'
    refine hnot ?_
    rw [bandFreeChild_transitions]
    exact List.mem_filter.mpr ⟨hL', by simp [of_decide_eq_true hdec]⟩
  · obtain ⟨hxR, hin⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlt, he⟩ : ∃ h : i.val < x.2.1.val, x.2.2 ⟨i.val, h⟩ = a := ⟨hin.1, hin.2.2⟩
    have hk := bandFitKeyLabel_some (i := i) (x := x) (a := a) ⟨hlt, he⟩
    refine Or.inr (Or.inl ⟨x, hxR, ?_, bandFit_mem_baseLabel_child C X₀ Xs Lsts hLsts hLstsOpen i x hk hU⟩)
    intro hL'
    refine hnot ?_
    rw [bandFreeChild_labels]
    exact Finset.mem_filter.mpr ⟨hL', hin⟩
  · obtain ⟨huR, hdec⟩ := List.mem_filter.mp hu
    obtain ⟨main, hlt, _, he⟩ := of_decide_eq_true hdec
    have hk := bandFitKeyUse_some (i := i) (u := u) (a := a) main ⟨hlt, he⟩
    refine Or.inr (Or.inr ⟨u, huR, ?_, bandFit_mem_baseUse_child C X₀ Xs Lsts hLsts hLstsOpen i u hk hU⟩)
    intro hL'
    refine hnot ?_
    rw [bandFreeChild_uses]
    exact List.mem_filter.mpr ⟨hL', by simp [of_decide_eq_true hdec]⟩

/-- A domain of the child's item-free floor at a band-`i` key that the earlier request lacks is a
base domain of an item that the later request adds. -/
private theorem bandFit_newBase_floor (C : PacketCore Tag F n b) (X₀ : ItemDomainLists m n b)
    (Xs : ℝ → ItemDomainLists m n b) (Lsts : ℝ → List (Set (ComplexSpace n)))
    (hLsts : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → U ∈ nhds (fun j => (b j : ℂ)))
    (hLstsOpen : ∀ (a : ℝ) (U : Set (ComplexSpace n)), U ∈ Lsts a → IsOpen U)
    (i : Fin m) {L R : PacketRequest m n k b} {a : ℝ} {U : Set (ComplexSpace n)}
    (haR : a ∈ bandChildKeys i R) (haL : a ∉ bandChildKeys i L) (hU : U ∈ Lsts a) :
    PacketRequest.NewBaseItemDomain C (bandFitLists C X₀ Xs Lsts hLsts hLstsOpen i) L R U := by
  have hkey := (bandChildKeys_mem_iff i R a).mp haR
  rcases hkey with ⟨sign, α, hmem, hlt, he⟩ | ⟨t, ht, hlt, he⟩ | ⟨u, hu, main, hlt, he⟩
  · have hxL : (sign, α) ∉ L.labels := fun h' =>
      haL ((bandChildKeys_mem_iff i L a).mpr (Or.inl ⟨sign, α, h', hlt, he⟩))
    exact Or.inr (Or.inl ⟨(sign, α), hmem, hxL,
      bandFit_mem_baseLabel_floor C X₀ Xs Lsts hLsts hLstsOpen i (sign, α)
        (bandFitKeyLabel_some ⟨hlt, he⟩) hU⟩)
  · have htL : t ∉ L.transitions := fun h' =>
      haL ((bandChildKeys_mem_iff i L a).mpr (Or.inr (Or.inl ⟨t, h', hlt, he⟩)))
    exact Or.inl ⟨t, ht, htL,
      bandFit_mem_baseTransition_floor C X₀ Xs Lsts hLsts hLstsOpen i t (bandFitKeyTrans_some ⟨hlt, he⟩) hU⟩
  · have huL : u ∉ L.domainUses := fun h' =>
      haL ((bandChildKeys_mem_iff i L a).mpr (Or.inr (Or.inr ⟨u, h', main, hlt, he⟩)))
    exact Or.inr (Or.inr ⟨u, hu, huL,
      bandFit_mem_baseUse_floor C X₀ Xs Lsts hLsts hLstsOpen i u (bandFitKeyUse_some main ⟨hlt, he⟩) hU⟩)

/-- The labels of a requested tail are those of the request and the two roots. -/
private theorem bandFit_mem_tailRequested {i : Fin m} {π : Space i.val} {S : PacketRequest m n k b}
    {x : Bool × PacketLabel m} (h : x ∈ (tailRequested i π S).labels) :
    x ∈ S.labels ∨ x = (true, ⟨i.castSucc, π⟩) ∨ x = (false, ⟨i.castSucc, π⟩) := by
  have h' : x ∈ S.labels ∪ PacketRequest.rootPair i π := h
  rw [Finset.mem_union] at h'
  rcases h' with h' | h'
  · exact Or.inl h'
  · unfold PacketRequest.rootPair at h'
    rw [Finset.mem_insert, Finset.mem_singleton] at h'
    exact Or.inr h'

/-- A root label of a band lies in every request's requested tail. -/
private theorem bandFit_root_mem_tail (i : Fin m) (π : Space i.val) (S : PacketRequest m n k b)
    (sign : Bool) :
    (sign, (⟨i.castSucc, π⟩ : PacketLabel m)) ∈ (tailRequested i π S).labels := by
  show (sign, ⟨i.castSucc, π⟩) ∈ S.labels ∪ PacketRequest.rootPair i π
  exact Finset.mem_union_right _ (by cases sign <;> simp [PacketRequest.rootPair])

private theorem bandFit_mem_labelTerminal (C : PacketCore Tag F n b) {sign : Bool}
    {α : PacketLabel m} (hα : α.1 = Fin.last m) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.labelTerminalDomains C (sign, α) := by
  unfold PacketRequest.labelTerminalDomains
  rw [dif_pos hα]
  exact List.mem_singleton.mpr rfl

private theorem bandFit_mem_window (C : PacketCore Tag F n b) {sign : Bool} {α : PacketLabel m}
    (hα : α.1 = Fin.last m) {t : TransitionRequest m} {a : ℝ}
    (ha : a < max 0 t.budget + 1)
    (hcase : (t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.transitionWindowDomains C t :=
  (bandFit_window_mem C t).mpr ⟨sign, α, hα, a, ha, hcase, rfl⟩

private theorem terminal_mem_baseUse (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.labelTerminalDomains C (u.sign, u.label)) : U ∈ Y.baseUse C u := by
  unfold ItemDomainLists.baseUse
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem window_mem_baseTransition (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.transitionWindowDomains C t) : U ∈ Y.baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  exact List.mem_append_left _ (List.mem_append_left _ h)

/-- The demand of a band tail fits item by item on lists chosen once.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
private theorem bandDemand_itemFits {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA) :
    ∃ X : ItemDomainLists m n b, ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest i π L)
      (hR : PrefixTailRequest i π R), L.Refines R →
        DemandItemFits C X L R (bandDemand BA RE L hL) (bandDemand BA RE R hR) := by
  classical
  obtain ⟨X₀, hX₀⟩ := RE.demand_itemFits
  let Xs : ℝ → ItemDomainLists m n b := fun a => Classical.choose ((BD.tail a).demand_itemFits)
  let Lsts : ℝ → List (Set (ComplexSpace n)) := fun a => Classical.choose ((BD.tail a).demand_floor)
  have hXs : ∀ (a : ℝ) (L' R' : PacketRequest m n k b)
      (hL' : PrefixTailRequest ⟨i.val + 1, hi⟩ (Fin.snoc π a) L')
      (hR' : PrefixTailRequest ⟨i.val + 1, hi⟩ (Fin.snoc π a) R'), L'.Refines R' →
      DemandItemFits C (Xs a) L' R' ((BD.tail a).demand L' hL') ((BD.tail a).demand R' hR') :=
    fun a => Classical.choose_spec ((BD.tail a).demand_itemFits)
  have hFl : ∀ a : ℝ, (∀ U ∈ Lsts a, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lsts a, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest ⟨i.val + 1, hi⟩ (Fin.snoc π a) E),
        E.ItemFree (PacketRequest.rootPair ⟨i.val + 1, hi⟩ (Fin.snoc π a)) →
        DemandFloor C (Lsts a) E ((BD.tail a).demand E hE) :=
    fun a => Classical.choose_spec ((BD.tail a).demand_floor)
  let Xbig : ItemDomainLists m n b := bandFitLists C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i
  refine ⟨Xbig, ?_⟩
  intro L R hL hR hLR
  have hLRc : L.Refines R := hLR
  obtain ⟨hRefLab, hRefJ, hRefD, hRefU, hRefW, hRefE, hRefT, hRefN, hRefJet, hRefTay, hRefB,
    hRefSm, hRefLg, hRefReq⟩ := hLR
  -- the parts of the later demand
  have labR : ∀ x : Bool × PacketLabel m, x ∈ (bandDemand BA RE R hR).labels →
      x ∈ (tailRequested i π R).labels ∨ x ∈ (RE.demand R hR).labels ∨
        ∃ a ∈ bandChildKeys i R, x ∈ (childDemand BD a R).labels := by
    intro x hx
    have hx' : x ∈ (joinReqs (tailRequested i π R) (demandParts BA RE R hR)).labels := hx
    rw [joinReqs_mem_labels] at hx'
    rw [demandParts] at hx'
    rcases hx' with h | ⟨p, hp, hpx⟩
    · exact Or.inl h
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inr (Or.inl hpx)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
        exact Or.inr (Or.inr ⟨a, ha, hpx⟩)
  have useR : ∀ u : PacketDomainUse m, u ∈ (bandDemand BA RE R hR).domainUses →
      u ∈ (tailRequested i π R).domainUses ∨ u ∈ (RE.demand R hR).domainUses ∨
        ∃ a ∈ bandChildKeys i R, u ∈ (childDemand BD a R).domainUses := by
    intro u hu
    have hu' : u ∈ (joinReqs (tailRequested i π R) (demandParts BA RE R hR)).domainUses := hu
    rw [joinReqs_mem_uses] at hu'
    rw [demandParts] at hu'
    rcases hu' with h | ⟨p, hp, hpu⟩
    · exact Or.inl h
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inr (Or.inl hpu)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
        exact Or.inr (Or.inr ⟨a, ha, hpu⟩)
  have trR : ∀ t : TransitionRequest m, t ∈ (bandDemand BA RE R hR).transitions →
      t ∈ (tailRequested i π R).transitions ∨ t ∈ (RE.demand R hR).transitions ∨
        ∃ a ∈ bandChildKeys i R, t ∈ (childDemand BD a R).transitions := by
    intro t ht
    have ht' : t ∈ (joinReqs (tailRequested i π R) (demandParts BA RE R hR)).transitions := ht
    rw [joinReqs_mem_transitions] at ht'
    rw [demandParts] at ht'
    rcases ht' with h | ⟨p, hp, hpt⟩
    · exact Or.inl h
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inr (Or.inl hpt)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
        exact Or.inr (Or.inr ⟨a, ha, hpt⟩)
  -- membership in the earlier demand
  have labL : ∀ p : PacketRequest m n k b, p ∈ demandParts BA RE L hL →
      ∀ x : Bool × PacketLabel m, x ∈ p.labels → x ∈ (bandDemand BA RE L hL).labels := by
    intro p hp x hx
    exact (joinReqs_mem_labels _ _ _).2 (Or.inr ⟨p, hp, hx⟩)
  have useL : ∀ p : PacketRequest m n k b, p ∈ demandParts BA RE L hL →
      ∀ u : PacketDomainUse m, u ∈ p.domainUses → u ∈ (bandDemand BA RE L hL).domainUses := by
    intro p hp u hu
    exact (joinReqs_mem_uses _ _ _).2 (Or.inr ⟨p, hp, hu⟩)
  have trL : ∀ p : PacketRequest m n k b, p ∈ demandParts BA RE L hL →
      ∀ t : TransitionRequest m, t ∈ p.transitions → t ∈ (bandDemand BA RE L hL).transitions := by
    intro p hp t ht
    exact (joinReqs_mem_transitions _ _ _).2 (Or.inr ⟨p, hp, ht⟩)
  have reqL : ∀ p : PacketRequest m n k b, p ∈ demandParts BA RE L hL →
      ∀ U : Set (ComplexSpace n), U ∈ p.ordinaryDomainRequirements →
        U ∈ (bandDemand BA RE L hL).ordinaryDomainRequirements := by
    intro p hp U hU
    exact (joinReqs_mem_ordinaryDomainRequirements _ _ _).2 (Or.inr ⟨p, hp, hU⟩)
  have memDL : RE.demand L hL ∈ demandParts BA RE L hL := List.mem_cons_self
  have memChildL : ∀ a ∈ bandChildKeys i L, childDemand BD a L ∈ demandParts BA RE L hL :=
    fun a ha => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have tailLabL : ∀ x : Bool × PacketLabel m, x ∈ L.labels →
      x ∈ (bandDemand BA RE L hL).labels := fun x hx =>
    (joinReqs_mem_labels _ _ _).2 (Or.inl (by
      show x ∈ (tailRequested i π L).labels
      rw [show (tailRequested i π L).labels = L.labels ∪ PacketRequest.rootPair i π from rfl]
      exact Finset.mem_union_left _ hx))
  have tailUseL : ∀ u : PacketDomainUse m, u ∈ L.domainUses →
      u ∈ (bandDemand BA RE L hL).domainUses := fun u hu =>
    (joinReqs_mem_uses _ _ _).2 (Or.inl (by simpa [tailRequested] using hu))
  have tailTrL : ∀ t : TransitionRequest m, t ∈ L.transitions →
      t ∈ (bandDemand BA RE L hL).transitions := fun t ht =>
    (joinReqs_mem_transitions _ _ _).2 (Or.inl (by simpa [tailRequested] using ht))
  -- new items of the requested tail are new items of the request
  have tailNewLab : ∀ x : Bool × PacketLabel m, x ∈ (tailRequested i π R).labels →
      x ∉ (bandDemand BA RE L hL).labels → x ∈ R.labels ∧ x ∉ L.labels := by
    intro x htail hxL
    refine ⟨?_, fun h' => hxL (tailLabL x h')⟩
    rcases bandFit_mem_tailRequested htail with h | h | h
    · exact h
    · exfalso
      exact hxL ((joinReqs_mem_labels _ _ _).2 (Or.inl (by
        rw [h]; exact bandFit_root_mem_tail i π L true)))
    · exfalso
      exact hxL ((joinReqs_mem_labels _ _ _).2 (Or.inl (by
        rw [h]; exact bandFit_root_mem_tail i π L false)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. terminal labels that the later demand may use beyond the earlier one
    intro sign α hα hNew
    have hcoef : (C.coefficient sign (α.terminalExponent hα)).domain ∈
        PacketRequest.labelTerminalDomains C (sign, α) := bandFit_mem_labelTerminal C hα
    rcases hNew with ⟨hmem, hnot⟩ | ⟨u, hu, hnot, hs, hl⟩ | ⟨t, ht, hnot, a, ha, hcase⟩
    · rcases labR (sign, α) hmem with htail | hroot | ⟨a', ha', hchild⟩
      · obtain ⟨hxR, hxL⟩ := tailNewLab (sign, α) htail hnot
        exact Or.inr (Or.inl ⟨(sign, α), hxR, hxL, terminal_mem_baseLabel C Xbig (sign, α) hcoef⟩)
      · have hxdL : (sign, α) ∉ (RE.demand L hL).labels := fun h' => hnot (labL _ memDL _ h')
        exact bandFit_newBase_X₀ C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i
          ((hX₀ L R hL hR hLRc).1 sign α hα (Or.inl ⟨hroot, hxdL⟩))
      · by_cases haL : a' ∈ bandChildKeys i L
        · have hxa : (sign, α) ∉ (childDemand BD a' L).labels := fun h' =>
            hnot (labL _ (memChildL a' haL) _ h')
          exact bandFit_newBase_childOld C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i π
            ((hXs a' (childReq i π a' L) (childReq i π a' R) (childReq_isPrefix i hi π a' L)
              (childReq_isPrefix i hi π a' R) (childReq_refines i π a' hLRc)).1 sign α hα
              (Or.inl ⟨hchild, hxa⟩))
        · by_cases hQ : (sign, α) ∈ (bandFreeDemand BD L a').labels
          · have hNE : (sign, α) ∉ (bandFreeChild i π L a').labels := by
              rw [bandFreeChild_labels_empty haL]
              exact Finset.notMem_empty _
            exact bandFit_newBase_floor C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i ha' haL
              (((hFl a').2.2 (bandFreeChild i π L a') (bandFreeChild_isPrefix i hi π a' L)
                (bandFreeChild_itemFree haL)).1 sign α hα (Or.inl ⟨hQ, hNE⟩))
          · exact bandFit_newBase_childNew C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hi π
              ((hXs a' (bandFreeChild i π L a') (childReq i π a' R)
                (bandFreeChild_isPrefix i hi π a' L) (childReq_isPrefix i hi π a' R)
                (bandFreeChild_refines hLRc i π a')).1 sign α hα (Or.inl ⟨hchild, hQ⟩))
    · have hcoefUse : (C.coefficient sign (α.terminalExponent hα)).domain ∈
          PacketRequest.labelTerminalDomains C (u.sign, u.label) := by
        rw [hs, hl]
        exact hcoef
      rcases useR u hu with htail | hroot | ⟨a', ha', hchild⟩
      · have huR : u ∈ R.domainUses := by simpa [tailRequested] using htail
        have huL : u ∉ L.domainUses := fun h' => hnot (tailUseL u h')
        exact Or.inr (Or.inr ⟨u, huR, huL, terminal_mem_baseUse C Xbig u hcoefUse⟩)
      · have hudL : u ∉ (RE.demand L hL).domainUses := fun h' => hnot (useL _ memDL u h')
        exact bandFit_newBase_X₀ C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i
          ((hX₀ L R hL hR hLRc).1 sign α hα (Or.inr (Or.inl ⟨u, hroot, hudL, hs, hl⟩)))
      · by_cases haL : a' ∈ bandChildKeys i L
        · have hua : u ∉ (childDemand BD a' L).domainUses := fun h' => hnot (useL _ (memChildL a' haL) u h')
          exact bandFit_newBase_childOld C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i π
            ((hXs a' (childReq i π a' L) (childReq i π a' R) (childReq_isPrefix i hi π a' L)
              (childReq_isPrefix i hi π a' R) (childReq_refines i π a' hLRc)).1 sign α hα
              (Or.inr (Or.inl ⟨u, hchild, hua, hs, hl⟩)))
        · by_cases hQ : u ∈ (bandFreeDemand BD L a').domainUses
          · have hNE : u ∉ (bandFreeChild i π L a').domainUses := by
              rw [bandFreeChild_uses_nil haL]
              exact List.not_mem_nil
            exact bandFit_newBase_floor C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i ha' haL
              (((hFl a').2.2 (bandFreeChild i π L a') (bandFreeChild_isPrefix i hi π a' L)
                (bandFreeChild_itemFree haL)).1 sign α hα (Or.inr (Or.inl ⟨u, hQ, hNE, hs, hl⟩)))
          · exact bandFit_newBase_childNew C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hi π
              ((hXs a' (bandFreeChild i π L a') (childReq i π a' R)
                (bandFreeChild_isPrefix i hi π a' L) (childReq_isPrefix i hi π a' R)
                (bandFreeChild_refines hLRc i π a')).1 sign α hα (Or.inr (Or.inl ⟨u, hchild, hQ, hs, hl⟩)))
    · have hwindow : (C.coefficient sign (α.terminalExponent hα)).domain ∈
          PacketRequest.transitionWindowDomains C t := bandFit_mem_window C hα ha hcase
      rcases trR t ht with htail | hroot | ⟨a', ha', hchild⟩
      · have htR : t ∈ R.transitions := by simpa [tailRequested] using htail
        have htL : t ∉ L.transitions := fun h' => hnot (tailTrL t h')
        exact Or.inl ⟨t, htR, htL, window_mem_baseTransition C Xbig t hwindow⟩
      · have htdL : t ∉ (RE.demand L hL).transitions := fun h' => hnot (trL _ memDL t h')
        exact bandFit_newBase_X₀ C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i
          ((hX₀ L R hL hR hLRc).1 sign α hα (Or.inr (Or.inr ⟨t, hroot, htdL, a, ha, hcase⟩)))
      · by_cases haL : a' ∈ bandChildKeys i L
        · have hta : t ∉ (childDemand BD a' L).transitions := fun h' =>
            hnot (trL _ (memChildL a' haL) t h')
          exact bandFit_newBase_childOld C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i π
            ((hXs a' (childReq i π a' L) (childReq i π a' R) (childReq_isPrefix i hi π a' L)
              (childReq_isPrefix i hi π a' R) (childReq_refines i π a' hLRc)).1 sign α hα
              (Or.inr (Or.inr ⟨t, hchild, hta, a, ha, hcase⟩)))
        · by_cases hQ : t ∈ (bandFreeDemand BD L a').transitions
          · have hNE : t ∉ (bandFreeChild i π L a').transitions := by
              rw [bandFreeChild_transitions_nil haL]
              exact List.not_mem_nil
            exact bandFit_newBase_floor C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i ha' haL
              (((hFl a').2.2 (bandFreeChild i π L a') (bandFreeChild_isPrefix i hi π a' L)
                (bandFreeChild_itemFree haL)).1 sign α hα
                (Or.inr (Or.inr ⟨t, hQ, hNE, a, ha, hcase⟩)))
          · exact bandFit_newBase_childNew C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hi π
              ((hXs a' (bandFreeChild i π L a') (childReq i π a' R)
                (bandFreeChild_isPrefix i hi π a' L) (childReq_isPrefix i hi π a' R)
                (bandFreeChild_refines hLRc i π a')).1 sign α hα
                (Or.inr (Or.inr ⟨t, hchild, hQ, a, ha, hcase⟩)))
  · -- 2. ordinary domain requirements of the later demand
    intro U hU hU₀ hUR
    have hU' : U ∈ (joinReqs (unionReq (tailRequested i π R) (RE.demand R hR))
        ((bandChildKeys i R).map (fun a => childDemand BD a R))).ordinaryDomainRequirements := hU
    rw [joinReqs_mem_ordinaryDomainRequirements] at hU'
    rcases hU' with h | ⟨p, hp, hU'⟩
    · rw [unionReq_ordinaryDomainRequirements, List.mem_append] at h
      rcases h with h | h
      · exact absurd (by simpa [tailRequested] using h) hUR
      · have hUdL : U ∉ (RE.demand L hL).ordinaryDomainRequirements := fun h' =>
          hU₀ (reqL _ memDL U h')
        exact bandFit_newBase_X₀ C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i
          ((hX₀ L R hL hR hLRc).2.1 U h hUdL hUR)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      have hUR' : U ∉ (childReq i π a R).ordinaryDomainRequirements := by
        simpa [childReq] using hUR
      by_cases haL : a ∈ bandChildKeys i L
      · have hUa : U ∉ (childDemand BD a L).ordinaryDomainRequirements := fun h' =>
          hU₀ (reqL _ (memChildL a haL) U h')
        exact bandFit_newBase_childOld C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i π
          ((hXs a (childReq i π a L) (childReq i π a R) (childReq_isPrefix i hi π a L)
            (childReq_isPrefix i hi π a R) (childReq_refines i π a hLRc)).2.1 U hU' hUa hUR')
      · by_cases hQ : U ∈ (bandFreeDemand BD L a).ordinaryDomainRequirements
        · have hNE : U ∉ (bandFreeChild i π L a).ordinaryDomainRequirements := by
            rw [bandFreeChild_requirements]
            exact List.not_mem_nil
          exact bandFit_newBase_floor C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i ha haL
            (((hFl a).2.2 (bandFreeChild i π L a) (bandFreeChild_isPrefix i hi π a L)
              (bandFreeChild_itemFree haL)).2.1 U hQ hNE)
        · exact bandFit_newBase_childNew C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hi π
            ((hXs a (bandFreeChild i π L a) (childReq i π a R) (bandFreeChild_isPrefix i hi π a L)
              (childReq_isPrefix i hi π a R) (bandFreeChild_refines hLRc i π a)).2.1 U hU' hQ hUR')
  · -- 3. base item domains of items that the later demand adds
    intro U hU
    unfold PacketRequest.NewItemDomain at hU
    rcases hU with ⟨t, ht, htP, hUt⟩ | ⟨x, hx, hxP, hUx⟩ | ⟨u, hu, huP, hUu⟩
    · rcases trR t ht with htail | hroot | ⟨a, ha, hchild⟩
      · have htR : t ∈ R.transitions := by simpa [tailRequested] using htail
        have htL : t ∉ L.transitions := fun h' => htP (tailTrL t h')
        exact Or.inl ⟨t, htR, htL, transitionDomains_mem_baseTransition C Xbig t hUt⟩
      · have htdL : t ∉ (RE.demand L hL).transitions := fun h' => htP (trL _ memDL t h')
        exact bandFit_newBase_X₀ C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i
          ((hX₀ L R hL hR hLRc).2.2.1 U (Or.inl ⟨t, hroot, htdL, hUt⟩))
      · by_cases haL : a ∈ bandChildKeys i L
        · have hta : t ∉ (childDemand BD a L).transitions := fun h' => htP (trL _ (memChildL a haL) t h')
          exact bandFit_newBase_childOld C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i π
            ((hXs a (childReq i π a L) (childReq i π a R) (childReq_isPrefix i hi π a L)
              (childReq_isPrefix i hi π a R) (childReq_refines i π a hLRc)).2.2.1 U
              (Or.inl ⟨t, hchild, hta, hUt⟩))
        · by_cases hQ : t ∈ (bandFreeDemand BD L a).transitions
          · have hNE : t ∉ (bandFreeChild i π L a).transitions := by
              rw [bandFreeChild_transitions_nil haL]
              exact List.not_mem_nil
            exact bandFit_newBase_floor C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i ha haL
              (((hFl a).2.2 (bandFreeChild i π L a) (bandFreeChild_isPrefix i hi π a L)
                (bandFreeChild_itemFree haL)).2.2.1 U (Or.inl ⟨t, hQ, hNE, hUt⟩))
          · exact bandFit_newBase_childNew C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hi π
              ((hXs a (bandFreeChild i π L a) (childReq i π a R) (bandFreeChild_isPrefix i hi π a L)
                (childReq_isPrefix i hi π a R) (bandFreeChild_refines hLRc i π a)).2.2.1 U
                (Or.inl ⟨t, hchild, hQ, hUt⟩))
    · rcases labR x hx with htail | hroot | ⟨a, ha, hchild⟩
      · obtain ⟨hxR, hxL⟩ := tailNewLab x htail hxP
        exact Or.inr (Or.inl ⟨x, hxR, hxL, labelDomains_mem_baseLabel C Xbig x hUx⟩)
      · have hxdL : x ∉ (RE.demand L hL).labels := fun h' => hxP (labL _ memDL x h')
        exact bandFit_newBase_X₀ C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i
          ((hX₀ L R hL hR hLRc).2.2.1 U (Or.inr (Or.inl ⟨x, hroot, hxdL, hUx⟩)))
      · by_cases haL : a ∈ bandChildKeys i L
        · have hxa : x ∉ (childDemand BD a L).labels := fun h' => hxP (labL _ (memChildL a haL) x h')
          exact bandFit_newBase_childOld C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i π
            ((hXs a (childReq i π a L) (childReq i π a R) (childReq_isPrefix i hi π a L)
              (childReq_isPrefix i hi π a R) (childReq_refines i π a hLRc)).2.2.1 U
              (Or.inr (Or.inl ⟨x, hchild, hxa, hUx⟩)))
        · by_cases hQ : x ∈ (bandFreeDemand BD L a).labels
          · have hNE : x ∉ (bandFreeChild i π L a).labels := by
              rw [bandFreeChild_labels_empty haL]
              exact Finset.notMem_empty _
            exact bandFit_newBase_floor C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i ha haL
              (((hFl a).2.2 (bandFreeChild i π L a) (bandFreeChild_isPrefix i hi π a L)
                (bandFreeChild_itemFree haL)).2.2.1 U (Or.inr (Or.inl ⟨x, hQ, hNE, hUx⟩)))
          · exact bandFit_newBase_childNew C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hi π
              ((hXs a (bandFreeChild i π L a) (childReq i π a R) (bandFreeChild_isPrefix i hi π a L)
                (childReq_isPrefix i hi π a R) (bandFreeChild_refines hLRc i π a)).2.2.1 U
                (Or.inr (Or.inl ⟨x, hchild, hQ, hUx⟩)))
    · rcases useR u hu with htail | hroot | ⟨a, ha, hchild⟩
      · have huR : u ∈ R.domainUses := by simpa [tailRequested] using htail
        have huL : u ∉ L.domainUses := fun h' => huP (tailUseL u h')
        exact Or.inr (Or.inr ⟨u, huR, huL, useDomains_mem_baseUse C Xbig u hUu⟩)
      · have hudL : u ∉ (RE.demand L hL).domainUses := fun h' => huP (useL _ memDL u h')
        exact bandFit_newBase_X₀ C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i
          ((hX₀ L R hL hR hLRc).2.2.1 U (Or.inr (Or.inr ⟨u, hroot, hudL, hUu⟩)))
      · by_cases haL : a ∈ bandChildKeys i L
        · have hua : u ∉ (childDemand BD a L).domainUses := fun h' => huP (useL _ (memChildL a haL) u h')
          exact bandFit_newBase_childOld C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i π
            ((hXs a (childReq i π a L) (childReq i π a R) (childReq_isPrefix i hi π a L)
              (childReq_isPrefix i hi π a R) (childReq_refines i π a hLRc)).2.2.1 U
              (Or.inr (Or.inr ⟨u, hchild, hua, hUu⟩)))
        · by_cases hQ : u ∈ (bandFreeDemand BD L a).domainUses
          · have hNE : u ∉ (bandFreeChild i π L a).domainUses := by
              rw [bandFreeChild_uses_nil haL]
              exact List.not_mem_nil
            exact bandFit_newBase_floor C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i ha haL
              (((hFl a).2.2 (bandFreeChild i π L a) (bandFreeChild_isPrefix i hi π a L)
                (bandFreeChild_itemFree haL)).2.2.1 U (Or.inr (Or.inr ⟨u, hQ, hNE, hUu⟩)))
          · exact bandFit_newBase_childNew C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hi π
              ((hXs a (bandFreeChild i π L a) (childReq i π a R) (bandFreeChild_isPrefix i hi π a L)
                (childReq_isPrefix i hi π a R) (bandFreeChild_refines hLRc i π a)).2.2.1 U
                (Or.inr (Or.inr ⟨u, hchild, hQ, hUu⟩)))
  · -- 4. the room of the later demand contains the cuts of the earlier one
    intro V W hV hW hWV hcl
    have hclFloor : ∀ a ∈ bandChildKeys i R, a ∉ bandChildKeys i L →
        ∀ U ∈ Lsts a, closure V ⊆ U :=
      fun a ha haL U hU => hcl U (bandFit_newBase_floor C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i ha haL hU)
    have hVE : V ⊆ L.ordinary.larger := fun x hx => hRefLg (hV hx)
    have hWE : W ⊆ L.ordinary.smaller := fun x hx => hRefSm (hW hx)
    refine ⟨?_, ?_⟩
    · refine joinReqs_larger_of_subset (unionReq (tailRequested i π R) (RE.demand R hR))
        ((bandChildKeys i R).map (fun a => childDemand BD a R)) ?_ ?_
      · intro z hz
        refine ⟨hV hz.2, ?_⟩
        exact ((hX₀ L R hL hR hLRc).2.2.2 V W hV hW hWV
          (fun U hU => hcl U (bandFit_newBase_X₀ C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hU))).1
          ⟨joinReqs_larger_subset_part (tailRequested i π L) (demandParts BA RE L hL) memDL hz.1, hz.2⟩
      · intro p hp
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        by_cases haL : a ∈ bandChildKeys i L
        · intro z hz
          exact ((hXs a (childReq i π a L) (childReq i π a R) (childReq_isPrefix i hi π a L)
            (childReq_isPrefix i hi π a R) (childReq_refines i π a hLRc)).2.2.2 V W hV hW hWV
            (fun U hU => hcl U (bandFit_newBase_childOld C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i π hU))).1
            ⟨joinReqs_larger_subset_part (tailRequested i π L) (demandParts BA RE L hL)
              (memChildL a haL) hz.1, hz.2⟩
        · intro z hz
          refine ((hXs a (bandFreeChild i π L a) (childReq i π a R) (bandFreeChild_isPrefix i hi π a L)
            (childReq_isPrefix i hi π a R) (bandFreeChild_refines hLRc i π a)).2.2.2 V W hV hW hWV
            (fun U hU => hcl U (bandFit_newBase_childNew C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hi π hU))).1
            ⟨?_, hz.2⟩
          obtain ⟨hlarg, _⟩ := ((hFl a).2.2 (bandFreeChild i π L a)
            (bandFreeChild_isPrefix i hi π a L)
            (bandFreeChild_itemFree haL)).2.2.2 V W hVE hWE hWV (hclFloor a ha haL)
          exact hlarg hz.2
    · refine joinReqs_smaller_of_subset (unionReq (tailRequested i π R) (RE.demand R hR))
        ((bandChildKeys i R).map (fun a => childDemand BD a R)) ?_ ?_
      · intro z hz
        refine ⟨hW hz.2, ?_⟩
        exact ((hX₀ L R hL hR hLRc).2.2.2 V W hV hW hWV
          (fun U hU => hcl U (bandFit_newBase_X₀ C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hU))).2
          ⟨joinReqs_smaller_subset_part (tailRequested i π L) (demandParts BA RE L hL) memDL hz.1, hz.2⟩
      · intro p hp
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        by_cases haL : a ∈ bandChildKeys i L
        · intro z hz
          exact ((hXs a (childReq i π a L) (childReq i π a R) (childReq_isPrefix i hi π a L)
            (childReq_isPrefix i hi π a R) (childReq_refines i π a hLRc)).2.2.2 V W hV hW hWV
            (fun U hU => hcl U (bandFit_newBase_childOld C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i π hU))).2
            ⟨joinReqs_smaller_subset_part (tailRequested i π L) (demandParts BA RE L hL)
              (memChildL a haL) hz.1, hz.2⟩
        · intro z hz
          refine ((hXs a (bandFreeChild i π L a) (childReq i π a R) (bandFreeChild_isPrefix i hi π a L)
            (childReq_isPrefix i hi π a R) (bandFreeChild_refines hLRc i π a)).2.2.2 V W hV hW hWV
            (fun U hU => hcl U (bandFit_newBase_childNew C X₀ Xs Lsts (fun a => (hFl a).1) (fun a => (hFl a).2.1) i hi π hU))).2
            ⟨?_, hz.2⟩
          obtain ⟨_, hsmall⟩ := ((hFl a).2.2 (bandFreeChild i π L a)
            (bandFreeChild_isPrefix i hi π a L)
            (bandFreeChild_itemFree haL)).2.2.2 V W hVE hWE hWV (hclFloor a ha haL)
          exact hsmall hz.2


/-- The labels of the requested tail: the request's own labels with the two roots. -/
private theorem tailRequested_labels_eq (i : Fin m) (π : Space i.val) (E : PacketRequest m n k b) :
    (tailRequested i π E).labels = E.labels ∪ PacketRequest.rootPair i π := rfl

/-- A root label of a tail lies in its band. -/
private theorem rootPair_band_val {i : Fin m} {π : Space i.val} {sign : Bool} {α : PacketLabel m}
    (h : (sign, α) ∈ PacketRequest.rootPair i π) : α.1.val = i.val := by
  unfold PacketRequest.rootPair at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- An item-free request over the roots of a band has no band-`i` key. -/
private theorem bandChildKeys_of_itemFree {i : Fin m} {π : Space i.val}
    {E : PacketRequest m n k b} (hE : E.ItemFree (PacketRequest.rootPair i π)) :
    bandChildKeys i E = [] := by
  unfold PacketRequest.ItemFree at hE
  obtain ⟨hlab, huse, htrans, _⟩ := hE
  rw [List.eq_nil_iff_forall_not_mem]
  intro a ha
  rcases (bandChildKeys_mem_iff i E a).mp ha with
    ⟨sign, α, hmem, hlt, _⟩ | ⟨t, ht, _, _⟩ | ⟨u, hu, _, _, _⟩
  · have hv := rootPair_band_val (hlab hmem)
    omega
  · rw [htrans] at ht
    simp at ht
  · rw [huse] at hu
    simp at hu

/- Proof sketch. For an item-free `E` (roots `⟨i, π⟩`) there is no band-`i` key:
`bandChildKeys i E` reads the labels, uses and transitions at band `i + 1`, which `E` lacks. So
`bandDemand BA RE E hE` joins `tailRequested i π E` and `RE.demand E hE` only; the root part adds the
roots' `C.labelDomains`, and `RE.demand_floor` floors the other. `Lst :=` that list and `RE`'s.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
/-- The band demand of an item-free request adds only domains of one fixed list. -/
private theorem bandDemand_floor {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA) :
    ∃ Lst : List (Set (ComplexSpace n)), (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ (E : PacketRequest m n k b) (hE : PrefixTailRequest i π E),
        E.ItemFree (PacketRequest.rootPair i π) → DemandFloor C Lst E (bandDemand BA RE E hE) := by
  obtain ⟨LstR, hLstR, hLstROpen, hRE⟩ := RE.demand_floor
  have hRootNhds : ∀ U ∈ C.labelDomains (true, ⟨i.castSucc, π⟩) ++
      C.labelDomains (false, ⟨i.castSucc, π⟩), U ∈ nhds (fun j => (b j : ℂ)) := by
    intro U hU
    rcases List.mem_append.mp hU with hU | hU
    · exact C.labelDomains_nhds _ U hU
    · exact C.labelDomains_nhds _ U hU
  refine ⟨LstR ++ (C.labelDomains (true, ⟨i.castSucc, π⟩) ++
    C.labelDomains (false, ⟨i.castSucc, π⟩)), ?_, ?_, ?_⟩
  · intro U hU
    rcases List.mem_append.mp hU with hU | hU
    · exact hLstR U hU
    · exact hRootNhds U hU
  · intro U hU
    rcases List.mem_append.mp hU with hU | hU
    · exact hLstROpen U hU
    · rcases List.mem_append.mp hU with hU | hU
      · exact C.labelDomains_open _ U hU
      · exact C.labelDomains_open _ U hU
  intro E hE hItem
  have hBD : bandDemand BA RE E hE = unionReq (tailRequested i π E) (RE.demand E hE) := by
    unfold bandDemand demandParts
    rw [bandChildKeys_of_itemFree hItem]
    rfl
  have hF := hRE E hE hItem
  have hI := hItem
  unfold PacketRequest.ItemFree at hI
  obtain ⟨hlab, huse, htrans, hord⟩ := hI
  unfold DemandFloor at hF
  obtain ⟨h1, h2, h3, h4⟩ := hF
  rw [hBD]
  unfold DemandFloor
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- terminal labels: a new terminal label of the join is new for the band demand
    intro sign α hα hNew
    have hNewY : PacketRequest.NewLabel C E (RE.demand E hE) sign α := by
      unfold PacketRequest.NewLabel at hNew ⊢
      rcases hNew with ⟨hmem, hnot⟩ | ⟨u, hu, hu', hs, hl⟩ | ⟨t, ht, ht', rest⟩
      · simp only [unionReq_labels, tailRequested_labels_eq, Finset.mem_union] at hmem
        rcases hmem with (hE' | hR') | hY
        · exact absurd hE' hnot
        · exfalso
          have hv := rootPair_band_val hR'
          have hl : α.1.val = m := by simp [hα]
          have := i.isLt
          omega
        · exact Or.inl ⟨hY, hnot⟩
      · have hu2 : u ∈ (RE.demand E hE).domainUses := by
          rw [unionReq_uses, List.mem_append] at hu
          rcases hu with hu | hu
          · have h0 : u ∈ E.domainUses := hu
            rw [huse] at h0
            simp at h0
          · exact hu
        exact Or.inr (Or.inl ⟨u, hu2, hu', hs, hl⟩)
      · have ht2 : t ∈ (RE.demand E hE).transitions := by
          rw [unionReq_transitions, List.mem_append] at ht
          rcases ht with ht | ht
          · have h0 : t ∈ E.transitions := ht
            rw [htrans] at h0
            simp at h0
          · exact ht
        exact Or.inr (Or.inr ⟨t, ht2, ht', rest⟩)
    exact List.mem_append_left _ (h1 sign α hα hNewY)
  · -- ordinary domain requirements: those of the band demand are those of its one part
    intro U hU hUE
    rw [unionReq_ordinaryDomainRequirements, List.mem_append] at hU
    rcases hU with hU | hU
    · have h0 : U ∈ E.ordinaryDomainRequirements := hU
      rw [hord] at h0
      simp at h0
    · exact List.mem_append_left _ (h2 U hU hUE)
  · -- item domains: the root labels contribute their lists, the part the rest
    intro U hU
    unfold PacketRequest.NewItemDomain at hU
    rcases hU with ⟨t, ht, ht', hUt⟩ | ⟨x, hx, hx', hUx⟩ | ⟨u, hu, hu', hUu⟩
    · rw [unionReq_transitions, List.mem_append] at ht
      rcases ht with ht | ht
      · have h0 : t ∈ E.transitions := ht
        rw [htrans] at h0
        simp at h0
      · exact List.mem_append_left _ (h3 U (by
          unfold PacketRequest.NewItemDomain
          exact Or.inl ⟨t, ht, ht', hUt⟩))
    · simp only [unionReq_labels, tailRequested_labels_eq, Finset.mem_union] at hx
      rcases hx with (hxE | hxR) | hxY
      · exact absurd hxE hx'
      · unfold PacketRequest.rootPair at hxR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
        rcases hxR with rfl | rfl
        · exact List.mem_append_right _ (List.mem_append_left _ hUx)
        · exact List.mem_append_right _ (List.mem_append_right _ hUx)
      · exact List.mem_append_left _ (h3 U (by
          unfold PacketRequest.NewItemDomain
          exact Or.inr (Or.inl ⟨x, hxY, hx', hUx⟩)))
    · rw [unionReq_uses, List.mem_append] at hu
      rcases hu with hu | hu
      · have h0 : u ∈ E.domainUses := hu
        rw [huse] at h0
        simp at h0
      · exact List.mem_append_left _ (h3 U (by
          unfold PacketRequest.NewItemDomain
          exact Or.inr (Or.inr ⟨u, hu, hu', hUu⟩)))
  · -- room: the join's room is the intersection of the item-free request's room and the part's
    intro V W hV hW hWV hLV
    obtain ⟨hVR, hWR⟩ := h4 V W hV hW hWV (fun U hU => hLV U (List.mem_append_left _ hU))
    refine ⟨?_, ?_⟩
    · show V ⊆ E.ordinary.larger ∩ (RE.demand E hE).ordinary.larger
      exact Set.subset_inter hV hVR
    · show W ⊆ E.ordinary.smaller ∩ (RE.demand E hE).ordinary.smaller
      exact Set.subset_inter hW hWR

private def realSup (base : ℝ) (xs : List ℝ) : ℝ :=
  xs.foldl max base

private theorem le_realSup_base (base : ℝ) (xs : List ℝ) : base ≤ realSup base xs := by
  induction xs generalizing base with
  | nil => exact le_rfl
  | cons y ys ih =>
    unfold realSup
    rw [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

private theorem le_realSup_of_mem (base : ℝ) (xs : List ℝ) {x : ℝ} (hx : x ∈ xs) :
    x ≤ realSup base xs := by
  induction xs generalizing base with
  | nil => cases hx
  | cons y ys ih =>
    unfold realSup
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right _ _) (le_realSup_base _ _)
    · exact ih _ hx

private def bandGrowth {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (L : PacketRequest m n k b) (K : ℝ) : ℝ :=
  realSup (max 1 (RE.growth L K))
    ((bandChildKeys i L).map fun a => (BD.tail a).growth (childReq i π a L) K)

/-- Band-`i` child keys are read from the labels, uses and transitions. -/
private theorem bandChildKeys_of_sameShape (i : Fin m) {L L' : PacketRequest m n k b}
    (h : L.SameGrowthShape L') : bandChildKeys i L = bandChildKeys i L' := by
  obtain ⟨hl, hu, ht, _⟩ := h
  unfold bandChildKeys
  rw [hl, hu, ht]

/-- The child request at one key keeps the labels, uses, transitions and words of that shape. -/
private theorem childReq_sameShape (i : Fin m) (π : Space i.val) (a : ℝ)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (childReq i π a L).SameGrowthShape (childReq i π a L') := by
  obtain ⟨hl, hu, ht, hd⟩ := h
  unfold PacketRequest.SameGrowthShape childReq
  exact ⟨by rw [hl], by rw [hu], by rw [ht], hd⟩

/-- The union of two requests of equal shapes has an equal shape. -/
private theorem unionReq_sameShape {X X' Y Y' : PacketRequest m n k b}
    (hX : X.SameGrowthShape X') (hY : Y.SameGrowthShape Y') :
    (unionReq X Y).SameGrowthShape (unionReq X' Y') := by
  obtain ⟨x1, x2, x3, x4⟩ := hX
  obtain ⟨y1, y2, y3, y4⟩ := hY
  unfold PacketRequest.SameGrowthShape
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unionReq_labels, unionReq_labels, x1, y1]
  · rw [unionReq_uses, unionReq_uses, x2, y2]
  · rw [unionReq_transitions, unionReq_transitions, x3, y3]
  · rw [unionReq_derivatives, unionReq_derivatives, x4, y4]

/-- Joining pairwise equal shapes, from bases of equal shape, keeps the shape. -/
private theorem joinReqs_sameShape {base base' : PacketRequest m n k b}
    {ps ps' : List (PacketRequest m n k b)} (hb : base.SameGrowthShape base')
    (hp : List.Forall₂ (fun p p' => p.SameGrowthShape p') ps ps') :
    (joinReqs base ps).SameGrowthShape (joinReqs base' ps') := by
  induction hp generalizing base base' with
  | nil =>
    rw [joinReqs_nil, joinReqs_nil]
    exact hb
  | cons hhead htail ih =>
    rw [joinReqs_cons, joinReqs_cons]
    exact ih (unionReq_sameShape hb hhead)

/-- Adding the two roots keeps equal shapes equal. -/
private theorem band_tailRequested_sameShape (i : Fin m) (π : Space i.val)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (tailRequested i π L).SameGrowthShape (tailRequested i π L') := by
  obtain ⟨hl, hu, ht, hd⟩ := h
  unfold PacketRequest.SameGrowthShape tailRequested
  exact ⟨by rw [hl], hu, ht, hd⟩

/-- The child tail's demand at one key reads only the shape of the request. -/
private theorem childDemand_sameShape {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (a : ℝ) {L L' : PacketRequest m n k b}
    (h : L.SameGrowthShape L') :
    (childDemand BD a L).SameGrowthShape (childDemand BD a L') := by
  unfold childDemand
  exact (BD.tail a).demand_sameShape (childReq i π a L) (childReq i π a L')
    (childReq_isPrefix i hi π a L) (childReq_isPrefix i hi π a L') (childReq_sameShape i π a h)

/-- Child demands along one key list have pairwise equal shapes. -/
private theorem childDemand_map_sameShape {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val}
    {root : Bool → LiftedFunction Tag (n + k)} (BD : BandData C D i hi π root)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') (keys : List ℝ) :
    List.Forall₂ (fun p p' => p.SameGrowthShape p')
      (keys.map fun a => childDemand BD a L) (keys.map fun a => childDemand BD a L') := by
  induction keys with
  | nil => exact List.Forall₂.nil
  | cons a _ ih =>
    rw [List.map_cons, List.map_cons]
    exact List.Forall₂.cons (childDemand_sameShape BD a h) ih

/-- The parts of a band demand read only the shape of the request. -/
private theorem demandParts_sameShape {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L L' : PacketRequest m n k b} (hL : PrefixTailRequest i π L)
    (hL' : PrefixTailRequest i π L') (h : L.SameGrowthShape L') :
    List.Forall₂ (fun p p' => p.SameGrowthShape p')
      (demandParts BA RE L hL) (demandParts BA RE L' hL') := by
  unfold demandParts
  refine List.Forall₂.cons (RE.demand_sameShape L L' hL hL' h) ?_
  rw [bandChildKeys_of_sameShape i h]
  exact childDemand_map_sameShape BD h (bandChildKeys i L')

/-- The band tail demand of requests of the same shape have the same shape. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
private theorem bandDemand_sameShape {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    {L L' : PacketRequest m n k b} (hL : PrefixTailRequest i π L) (hL' : PrefixTailRequest i π L')
    (h : L.SameGrowthShape L') : (bandDemand BA RE L hL).SameGrowthShape (bandDemand BA RE L' hL') := by
  unfold bandDemand
  exact joinReqs_sameShape (band_tailRequested_sameShape i π h)
    (demandParts_sameShape BA RE hL hL' h)

/-- The band tail growth constant reads only the shape of the request. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
private theorem bandGrowth_sameShape {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (L L' : PacketRequest m n k b) (h : L.SameGrowthShape L') (K : ℝ) :
    bandGrowth BA RE L K = bandGrowth BA RE L' K := by
  unfold bandGrowth
  rw [RE.growth_sameShape L L' h K, bandChildKeys_of_sameShape i h]
  refine congrArg (realSup (max 1 (RE.growth L' K))) ?_
  refine List.map_congr_left fun a _ => ?_
  exact (BD.tail a).growth_sameShape (childReq i π a L) (childReq i π a L')
    (childReq_sameShape i π a h) K

private theorem bandGrowth_raise {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (L : PacketRequest m n k b) (W K : ℝ) :
    bandGrowth BA RE (L.raiseSideWeight W) K = bandGrowth BA RE L K := by
  unfold bandGrowth
  rw [RE.growth_raiseSideWeight, bandChildKeys_raise]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [childReq_raise]
  exact (BD.tail a).growth_raiseSideWeight (childReq i π a L) W K

private def bandSide {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (L : PacketRequest m n k b) (K : ℝ) : ℝ :=
  realSup (RE.sideNeed L K)
    ((bandChildKeys i L).map fun a => (BD.tail a).sideNeed (childReq i π a L) K)

private theorem bandSide_raise {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (L : PacketRequest m n k b) (W K : ℝ) :
    bandSide BA RE (L.raiseSideWeight W) K = bandSide BA RE L K := by
  unfold bandSide
  rw [RE.sideNeed_raiseSideWeight, bandChildKeys_raise]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [childReq_raise]
  exact (BD.tail a).sideNeed_raiseSideWeight (childReq i π a L) W K

private theorem labelGrowth_of_refines {C : PacketCore Tag F n b} {R L S : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (hS : S.Refines L) {K : ℝ} (h : PacketLabelGrowth A E L K) : PacketLabelGrowth A E S K := by
  exact Hilbert16.PacketCalculus.PacketLabelGrowth.of_refines hS h

private theorem complexIndependentJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    ∀ x : ComplexSpace d, complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  induction word with
  | nil => intro _; rfl
  | cons _ rest ih =>
    intro x
    have hrest : complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 :=
      funext ih
    simp [complexIndependentJet, hrest]

private theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  unfold logPlusNorm
  rw [norm_zero, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]

private theorem scale_re_positive {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j i : Fin m} {z : ℂ} (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith [G.reference_positive sign j i z.re hz.1]) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem exceptional_nonnegative (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    exact Real.log_nonneg (by linarith [P.uncapped_positive i x h])

private theorem enteringExceptional_nonnegative (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative P _
  · exact le_rfl

private def castRaw {g g' : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (h : g = g') (L : LiftedEvaluation g D input) :
    LiftedEvaluation g' D input :=
  h ▸ L

private theorem castRaw_jet {g g' : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (h : g = g') (L : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (castRaw h L).jet word z = L.jet word z := by
  subst h
  rfl

private theorem castRaw_lift {g g' : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (h : g = g') (L : LiftedEvaluation g D input) :
    (castRaw h L).lift = L.lift := by
  subst h
  rfl

private def eqRaw {g : LiftedFunction Tag (n + k)} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (h : D = D') (L : LiftedEvaluation g D input) :
    LiftedEvaluation g D' input :=
  h ▸ L

private theorem eqRaw_jet {g : LiftedFunction Tag (n + k)} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (h : D = D') (L : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (eqRaw h L).jet word z = L.jet word z := by
  subst h
  rfl

private theorem eqRaw_lift {g : LiftedFunction Tag (n + k)} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (h : D = D') (L : LiftedEvaluation g D input) :
    (eqRaw h L).lift = L.lift := by
  subst h
  rfl

private def labelLift {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then E.lift sign ⟨α.1.val, h⟩ else E.terminalLift sign

private theorem labelLift_castSucc {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val) :
    labelLift E sign ⟨j.castSucc, α⟩ = E.lift sign j := by
  simp [labelLift]

private theorem labelLift_leaf {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (ν : Space m) :
    labelLift E sign (PacketLabel.leaf m ν) = E.terminalLift sign := by
  simp [labelLift, PacketLabel.leaf]

private def labelLive (i : Fin m) (π : Space i.val) (R : PacketRequest m n k b) (sign : Bool)
    (α : PacketLabel m) : Prop :=
  (sign, α) ∈ (tailRequested i π R).labels ∨ ∃ u ∈ R.domainUses, u.sign = sign ∧ u.label = α

private theorem key_of_label (i : Fin m) (π : Space i.val) (a : ℝ) {R : PacketRequest m n k b}
    {sign : Bool} {α : PacketLabel m} (hα : (sign, α) ∈ R.labels) (hin : InChild i π a α) :
    a ∈ bandChildKeys i R := by
  obtain ⟨hlt, _, hc⟩ := hin
  exact (bandChildKeys_mem_iff i R a).2 (Or.inl ⟨sign, α, hα, hlt, hc⟩)

private theorem key_of_use (i : Fin m) (π : Space i.val) (a : ℝ) {R : PacketRequest m n k b}
    {u : PacketDomainUse m} (hu : u ∈ R.domainUses) (main : u.backgroundNode = none)
    (hin : InChild i π a u.label) : a ∈ bandChildKeys i R := by
  obtain ⟨hlt, _, hc⟩ := hin
  exact (bandChildKeys_mem_iff i R a).2 (Or.inr (Or.inr ⟨u, hu, main, hlt, hc⟩))

private theorem later_label_mem {i : Fin m} {π : Space i.val} {R : PacketRequest m n k b}
    {sign : Bool} {α : PacketLabel m} (hα : (sign, α) ∈ (tailRequested i π R).labels)
    (hlt : i.val < α.1.val) : (sign, α) ∈ R.labels := by
  simp only [tailRequested, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with hα | hα | hα
  · exact hα
  · cases hα
    exact absurd hlt (lt_irrefl _)
  · cases hα
    exact absurd hlt (lt_irrefl _)

private theorem not_root_of_band {i : Fin m} {π : Space i.val} {α : PacketLabel m}
    (h : α.1.val ≠ i.val) : α ≠ ⟨i.castSucc, π⟩ := by
  intro hα
  apply h
  cases hα
  rfl

private theorem not_inChild_early {i : Fin m} {π : Space i.val} {α : PacketLabel m}
    (h : ¬ i.val < α.1.val) : ∀ a, ¬ InChild i π a α := by
  intro a ⟨hlt, _⟩
  exact h hlt

private theorem not_inChild_coord {i : Fin m} {π : Space i.val} {α : PacketLabel m} {a0 : ℝ}
    (hlt : i.val < α.1.val) (ha0 : a0 = α.2 ⟨i.val, hlt⟩) (h : ¬ InChild i π a0 α) :
    ∀ a, ¬ InChild i π a α := by
  intro a hin
  apply h
  obtain ⟨hlt', hπ, _⟩ := hin
  refine ⟨hlt, ?_, ?_⟩
  · intro l
    have hidx : (⟨l.val, lt_trans l.isLt hlt⟩ : Fin α.1.val) =
        ⟨l.val, lt_trans l.isLt hlt'⟩ := Fin.ext rfl
    rw [hidx]
    exact hπ l
  · exact ha0.symm

private theorem child_label_requested {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val} {a : ℝ}
    {R : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m} (hα : (sign, α) ∈ R.labels)
    (hin : InChild i π a α) :
    (sign, α) ∈ (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R)).labels :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hα, hin⟩))

private theorem child_use_requested {i : Fin m} {π : Space i.val} {a : ℝ}
    {R : PacketRequest m n k b} {u : PacketDomainUse m} (hu : u ∈ R.domainUses)
    (main : u.backgroundNode = none) (hin : InChild i π a u.label) : u ∈ (childReq i π a R).domainUses :=
  List.mem_filter.mpr ⟨hu, decide_eq_true ⟨main, hin⟩⟩

def reEval {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) (T : PacketTest F n b W) (E : PacketEvaluation C T) :
    TailEvalOn (bandPart i π R) BA.atlas E :=
  RE.evaluate R hR W
    (req_refines_trans
      (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR) (List.mem_cons_self))
      hW) T E

def childEval {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (a : ℝ)
    (ha : a ∈ bandChildKeys i R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) (T : PacketTest F n b W) (E : PacketEvaluation C T) :
    TailEvalOn (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R))
      (BD.tail a).atlas E :=
  (BD.tail a).evaluate (childReq i π a R) (childReq_isPrefix i hi π a R) W
    (req_refines_trans
      (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))) hW) T E

private def zeroRaw {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m)
    (hroot : α ≠ ⟨i.castSucc, π⟩) (hchild : ∀ a, ¬ InChild i π a α) :
    LiftedEvaluation (BA.atlas.raw sign α) Set.univ T.input where
  lift := labelLift E sign α
  jet := fun _ _ => 0
  locally_represented := by
    intro z _
    let rep := Classical.choose ((BA.other_raw sign α hroot hchild).1 (labelLift E sign α))
    have hspec :=
      Classical.choose_spec ((BA.other_raw sign α hroot hchild).1 (labelLift E sign α))
    refine ⟨Set.univ, rep, isOpen_univ, Set.mem_univ z, hspec.1, ?_⟩
    intro w _
    refine ⟨?_, ?_⟩
    · rw [hspec.2]
      exact Set.mem_univ _
    · intro word
      have hfun : (BA.atlas.raw sign α).value rep = fun _ => (0 : ℂ) := by
        funext x
        exact (BA.other_raw sign α hroot hchild).2 rep x
      rw [hfun]
      exact (complexIndependentJet_zero word (T.input w)).symm

private def blankRaw {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {g : LiftedFunction Tag (n + k)} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) : LiftedEvaluation g (∅ : Set ℂ) T.input where
  lift := labelLift E sign α
  jet := fun _ _ => 0
  locally_represented := fun _ hz => hz.elim

private def useRegion {R : PacketRequest m n k b} (T : PacketTest F n b R) (u : PacketDomainUse m) :
    Set ℂ :=
  match u.region with
  | .band => (T.geometry.room u.sign u.owner).domain
  | .collar => (T.geometry.room u.sign u.owner).collar
  | .fringe => (T.geometry.room u.sign u.owner).fringe

/-- Evaluate the coefficient at its current band and the attached tail at each later prefix.
See 04-calculus.tex:95–109,245–261,288–304,356–402. -/
def bandEval {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) (T : PacketTest F n b W) (E : PacketEvaluation C T) :
    TailEvalOn (tailRequested i π R) BA.atlas E := by
  let reE := reEval BA RE R hR W hW T E
  let childE := fun a ha => childEval BA RE R hR a ha W hW T E
  let domain : Bool → PacketLabel m → Set ℂ := fun sign α =>
    if α.1.val = i.val then reE.domain sign α
    else if hlt : i.val < α.1.val then
      let a := α.2 ⟨i.val, hlt⟩
      if hin : InChild i π a α then
        if ha : a ∈ bandChildKeys i R then (childE a ha).domain sign α else ∅
      else if _hlive : labelLive i π R sign α then Set.univ else ∅
    else if _hlive : labelLive i π R sign α then Set.univ else ∅
  let raw : ∀ sign α, LiftedEvaluation (BA.atlas.raw sign α) (domain sign α) T.input :=
    fun sign α =>
      if hband : α.1.val = i.val then
        eqRaw (by
          dsimp only [domain]
          rw [if_pos hband]) (reE.raw sign α)
      else if hlt : i.val < α.1.val then
        let a := α.2 ⟨i.val, hlt⟩
        if hin : InChild i π a α then
          if ha : a ∈ bandChildKeys i R then
            eqRaw (by
              dsimp only [domain]
              rw [if_neg hband, dif_pos hlt, dif_pos hin, dif_pos ha])
              (castRaw (BA.child_raw sign a α hin).symm ((childE a ha).raw sign α))
          else
            eqRaw (by
              dsimp only [domain]
              rw [if_neg hband, dif_pos hlt, dif_pos hin, dif_neg ha]) (blankRaw E sign α)
        else if hlive : labelLive i π R sign α then
          eqRaw (by
            dsimp only [domain]
            rw [if_neg hband, dif_pos hlt, dif_neg hin, dif_pos hlive])
            (zeroRaw BA E sign α (not_root_of_band hband)
              (not_inChild_coord hlt rfl hin))
        else
          eqRaw (by
            dsimp only [domain]
            rw [if_neg hband, dif_pos hlt, dif_neg hin, dif_neg hlive]) (blankRaw E sign α)
      else if hlive : labelLive i π R sign α then
        eqRaw (by
          dsimp only [domain]
          rw [if_neg hband, dif_neg hlt, dif_pos hlive])
          (zeroRaw BA E sign α (not_root_of_band hband) (not_inChild_early hlt))
      else
        eqRaw (by
          dsimp only [domain]
          rw [if_neg hband, dif_neg hlt, dif_neg hlive]) (blankRaw E sign α)
  let Hchild (a : ℝ) : RateThreshold m :=
    if ha : a ∈ bandChildKeys i R then (childE a ha).coverageThreshold else ⟨[]⟩
  have childrenLate : ∀ᶠ u in Filter.atTop,
      ∀ a ∈ bandChildKeys i R, (Hchild a).Ready T.path u := by
    apply (Filter.eventually_all_finite (List.finite_toSet (bandChildKeys i R))).mpr
    intro a ha
    change a ∈ bandChildKeys i R at ha
    simpa only [Hchild, dif_pos ha] using (childE a ha).coverage_ready
  let eventual := exists_path_threshold_of_eventually T.path (reE.coverage_ready.and childrenLate)
  let H := eventual.choose
  have readyRoot {u} (hr : H.Ready T.path u) : reE.coverageThreshold.Ready T.path u :=
    (eventual.choose_spec.2 u hr).1
  have readyChild (a : ℝ) (ha : a ∈ bandChildKeys i R) {u} (hr : H.Ready T.path u) :
      (childE a ha).coverageThreshold.Ready T.path u := by
    simpa only [Hchild, dif_pos ha] using (eventual.choose_spec.2 u hr).2 a ha
  refine {
    room := ⟨reE.room.ordinary, reE.room.path, reE.room.angles⟩
    coverageThreshold := H
    coverage_ready := eventual.choose_spec.1
    domain := domain
    domain_open := by
      intro sign α
      dsimp only [domain]
      split_ifs <;>
        first
          | exact reE.domain_open sign α
          | exact (childE _ _).domain_open sign α
          | exact isOpen_univ
          | exact isOpen_empty
    terminal_lift := by
      intro sign ν
      let β : PacketLabel m := PacketLabel.leaf m ν
      by_cases hband : β.1.val = i.val
      · dsimp only [raw]
        rw [dif_pos hband, eqRaw_lift]
        exact reE.terminal_lift sign ν
      · by_cases hlt : i.val < β.1.val
        · let a := β.2 ⟨i.val, hlt⟩
          by_cases hin : InChild i π a β
          · by_cases ha : a ∈ bandChildKeys i R
            · dsimp only [raw]
              rw [dif_neg hband, dif_pos hlt, dif_pos hin, dif_pos ha, eqRaw_lift, castRaw_lift]
              exact (childE a ha).terminal_lift sign ν
            · dsimp only [raw]
              rw [dif_neg hband, dif_pos hlt, dif_pos hin, dif_neg ha, eqRaw_lift]
              exact labelLift_leaf E sign ν
          · by_cases hlive : labelLive i π R sign β
            · dsimp only [raw]
              rw [dif_neg hband, dif_pos hlt, dif_neg hin, dif_pos hlive, eqRaw_lift]
              simpa [zeroRaw] using labelLift_leaf E sign ν
            · dsimp only [raw]
              rw [dif_neg hband, dif_pos hlt, dif_neg hin, dif_neg hlive, eqRaw_lift]
              exact labelLift_leaf E sign ν
        · by_cases hlive : labelLive i π R sign β
          · dsimp only [raw]
            rw [dif_neg hband, dif_neg hlt, dif_pos hlive, eqRaw_lift]
            simpa [zeroRaw] using labelLift_leaf E sign ν
          · dsimp only [raw]
            rw [dif_neg hband, dif_neg hlt, dif_neg hlive, eqRaw_lift]
            exact labelLift_leaf E sign ν
    raw := raw
    lift := ?_
    requested := ?_
    domain_uses := ?_ }
  · intro sign j α
    let β : PacketLabel m := ⟨j.castSucc, α⟩
    by_cases hband : β.1.val = i.val
    · dsimp only [raw]
      rw [dif_pos hband, eqRaw_lift]
      exact reE.lift sign j α
    · by_cases hlt : i.val < β.1.val
      · let a := β.2 ⟨i.val, hlt⟩
        by_cases hin : InChild i π a β
        · by_cases ha : a ∈ bandChildKeys i R
          · dsimp only [raw]
            rw [dif_neg hband, dif_pos hlt, dif_pos hin, dif_pos ha, eqRaw_lift, castRaw_lift]
            exact (childE a ha).lift sign j α
          · dsimp only [raw]
            rw [dif_neg hband, dif_pos hlt, dif_pos hin, dif_neg ha, eqRaw_lift]
            exact labelLift_castSucc E sign j α
        · by_cases hlive : labelLive i π R sign β
          · dsimp only [raw]
            rw [dif_neg hband, dif_pos hlt, dif_neg hin, dif_pos hlive, eqRaw_lift]
            simpa [zeroRaw] using labelLift_castSucc E sign j α
          · dsimp only [raw]
            rw [dif_neg hband, dif_pos hlt, dif_neg hin, dif_neg hlive, eqRaw_lift]
            exact labelLift_castSucc E sign j α
      · by_cases hlive : labelLive i π R sign β
        · dsimp only [raw]
          rw [dif_neg hband, dif_neg hlt, dif_pos hlive, eqRaw_lift]
          simpa [zeroRaw] using labelLift_castSucc E sign j α
        · dsimp only [raw]
          rw [dif_neg hband, dif_neg hlt, dif_neg hlive, eqRaw_lift]
          exact labelLift_castSucc E sign j α
  · intro sign j α hmem
    let β : PacketLabel m := ⟨j.castSucc, α⟩
    by_cases hband : β.1.val = i.val
    · have hsub := reE.requested sign j α (re_mem_label RE hR hmem hband)
      dsimp only [domain]
      rw [if_pos hband]
      exact fun _ hz => hsub ⟨hz.1, hz.2.1, readyRoot hz.2.2⟩
    · by_cases hlt : i.val < β.1.val
      · let a := β.2 ⟨i.val, hlt⟩
        by_cases hin : InChild i π a β
        · have hlab := later_label_mem hmem hlt
          have ha := key_of_label i π a hlab hin
          have hsub := (childE a ha).requested sign j α (child_label_requested hlab hin)
          dsimp only [domain]
          rw [if_neg hband, dif_pos hlt, dif_pos hin, dif_pos ha]
          exact fun _ hz => hsub ⟨hz.1, hz.2.1, readyChild a ha hz.2.2⟩
        · have hlive : labelLive i π R sign β := Or.inl hmem
          dsimp only [domain]
          rw [if_neg hband, dif_pos hlt, dif_neg hin, dif_pos hlive]
          exact Set.subset_univ _
      · exfalso
        have hge : i.val ≤ j.val := (tailRequested_isPrefix hR).1 sign β hmem
        have hne : j.val ≠ i.val := hband
        have hng : ¬ i.val < j.val := hlt
        omega
  · intro u hu hnone hguard
    have huR : u ∈ R.domainUses := by simpa [tailRequested] using hu
    by_cases hband : u.label.1.val = i.val
    · have huD : u ∈ (bandPart i π R).domainUses := by
        change u ∈ R.domainUses.filter (fun u => decide (u.label.1.val = i.val))
        exact List.mem_filter.mpr ⟨huR, decide_eq_true hband⟩
      have hsub := reE.domain_uses u huD hnone hguard
      dsimp only [domain]
      rw [if_pos hband]
      exact fun _ hz => hsub ⟨hz.1, hz.2.1, readyRoot hz.2.2⟩
    · by_cases hlt : i.val < u.label.1.val
      · let a := u.label.2 ⟨i.val, hlt⟩
        by_cases hin : InChild i π a u.label
        · have ha := key_of_use i π a huR hnone hin
          have huC := child_use_requested huR hnone hin
          have hsub := (childE a ha).domain_uses u huC hnone hguard
          dsimp only [domain]
          rw [if_neg hband, dif_pos hlt, dif_pos hin, dif_pos ha]
          exact fun _ hz => hsub ⟨hz.1, hz.2.1, readyChild a ha hz.2.2⟩
        · have hlive : labelLive i π R u.sign u.label := Or.inr ⟨u, huR, rfl, rfl⟩
          dsimp only [domain]
          rw [if_neg hband, dif_pos hlt, dif_neg hin, dif_pos hlive]
          exact Set.subset_univ _
      · have hlive : labelLive i π R u.sign u.label := Or.inr ⟨u, huR, rfl, rfl⟩
        dsimp only [domain]
        rw [if_neg hband, dif_neg hlt, dif_pos hlive]
        exact Set.subset_univ _

private theorem one_le_bandGrowth {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (L : PacketRequest m n k b) (K : ℝ) : 1 ≤ bandGrowth BA RE L K := by
  unfold bandGrowth
  exact le_trans (le_max_left _ _) (le_realSup_base _ _)

private theorem re_le_bandGrowth {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (L : PacketRequest m n k b) (K : ℝ) : RE.growth L K ≤ bandGrowth BA RE L K := by
  unfold bandGrowth
  exact le_trans (le_max_right _ _) (le_realSup_base _ _)

private theorem child_le_bandGrowth {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (L : PacketRequest m n k b) (K : ℝ) {a : ℝ} (ha : a ∈ bandChildKeys i L) :
    (BD.tail a).growth (childReq i π a L) K ≤ bandGrowth BA RE L K := by
  unfold bandGrowth
  exact le_realSup_of_mem _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

private theorem growth_loosen {v K K' scale exc : ℝ} (hv : v ≤ K * scale + K * exc)
    (hK : K ≤ K') (hs : 0 ≤ scale) (he : 0 ≤ exc) : v ≤ K' * scale + K' * exc :=
  hv.trans (add_le_add (mul_le_mul_of_nonneg_right hK hs) (mul_le_mul_of_nonneg_right hK he))

private theorem growth_loosen_side {v K K' scale : ℝ} (hv : v ≤ K * scale) (hK : K ≤ K')
    (hs : 0 ≤ scale) : v ≤ K' * scale :=
  hv.trans (mul_le_mul_of_nonneg_right hK hs)

private theorem bandEval_jet_re {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hband : α.1.val = i.val) :
    ((bandEval BA RE R hR W hW T E).raw sign α).jet word z =
      ((reEval BA RE R hR W hW T E).raw sign α).jet word z := by
  unfold bandEval
  simp only [dif_pos hband, eqRaw_jet]

private theorem bandEval_jet_child {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hband : α.1.val ≠ i.val) (hlt : i.val < α.1.val)
    (ha : α.2 ⟨i.val, hlt⟩ ∈ bandChildKeys i R)
    (hin : InChild i π (α.2 ⟨i.val, hlt⟩) α) :
    ((bandEval BA RE R hR W hW T E).raw sign α).jet word z =
      ((childEval BA RE R hR (α.2 ⟨i.val, hlt⟩) ha W hW T E).raw sign α).jet word z := by
  unfold bandEval
  simp only [dif_neg hband, dif_pos hlt, dif_pos hin, dif_pos ha, eqRaw_jet, castRaw_jet]

private theorem bandEval_jet_zero {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hband : α.1.val ≠ i.val) (hlt : i.val < α.1.val)
    (hin : ¬ InChild i π (α.2 ⟨i.val, hlt⟩) α) (hlive : labelLive i π R sign α) :
    ((bandEval BA RE R hR W hW T E).raw sign α).jet word z = 0 := by
  unfold bandEval
  simp only [dif_neg hband, dif_pos hlt, dif_neg hin, dif_pos hlive, eqRaw_jet, zeroRaw]

private theorem bandEval_jet_early {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hband : α.1.val ≠ i.val) (hlt : ¬ i.val < α.1.val) (hlive : labelLive i π R sign α) :
    ((bandEval BA RE R hR W hW T E).raw sign α).jet word z = 0 := by
  unfold bandEval
  simp only [dif_neg hband, dif_neg hlt, dif_pos hlive, eqRaw_jet, zeroRaw]

private theorem bandDemand_live {W L R : PacketRequest m n k b} {T : PacketTest F n b W}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (i : Fin m) (π : Space i.val)
    (h : L.Refines R) (used : T.MainDemandAt L sign α z) : labelLive i π R sign α := by
  rcases used with ⟨_, _, _, hα, _⟩ | ⟨u, hu, _, hs, ha, _⟩
  · exact Or.inl (Finset.mem_union_left _ (h.1 hα))
  · exact Or.inr ⟨u, h.2.2.2.1 u hu, hs, ha⟩

private theorem bandChildDemandAt {W L : PacketRequest m n k b} {T : PacketTest F n b W}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} {i : Fin m} {π : Space i.val} {a : ℝ}
    (used : T.MainDemandAt L sign α z) (hin : InChild i π a α) :
    a ∈ bandChildKeys i L ∧ T.MainDemandAt (childReq i π a L) sign α z := by
  rcases used with ⟨j, v, eq, hα, hz⟩ | ⟨u, hu, hb, hs, ha, rest⟩
  · exact ⟨key_of_label i π a hα hin, Or.inl ⟨j, v, eq, Finset.mem_filter.mpr ⟨hα, hin⟩, hz⟩⟩
  · have hin' : InChild i π a u.label := ha.symm ▸ hin
    exact ⟨key_of_use i π a hu hb hin', Or.inr ⟨u, child_use_requested hu hb hin', hb, hs, ha, rest⟩⟩

private theorem bandGrowthOfBase {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (L : PacketRequest m n k b)
    (hL : PrefixTailRequest i π L) (K : ℝ) (hExt : L.GrowthExtension R)
    (hGrow : PacketLabelGrowth A E (bandDemand BA RE L hL) K) :
    TailLabelGrowth L (tailRequested i π R) BA.atlas A
      (fun a => bandEval BA RE R hR W hW (A.test a) (E a)) (bandGrowth BA RE L K) := by
  have hGrowRe : PacketLabelGrowth A E (RE.demand L hL) K :=
    labelGrowth_of_refines
      (joinReqs_refines_part (tailRequested i π L) (demandParts BA RE L hL) (List.mem_cons_self))
      hGrow
  have hGrowChild (a : ℝ) (ha : a ∈ bandChildKeys i L) :
      PacketLabelGrowth A E (childDemand BD a L) K :=
    labelGrowth_of_refines
      (joinReqs_refines_part (tailRequested i π L) (demandParts BA RE L hL)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩)))
      hGrow
  have hReFull :=
    RE.growthOfBase R hR W
      (req_refines_trans
        (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR) (List.mem_cons_self))
        hW)
      ι A E L hL K hExt hGrowRe
  unfold TailLabelGrowth at hReFull
  rcases hReFull with ⟨Hre, hReExpr, hReBelow, hReFringe⟩
  have hEx (a : ℝ) (ha : a ∈ bandChildKeys i L) :
      TailLabelGrowth (childReq i π a L)
        (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R))
        (BD.tail a).atlas A
        (fun t => childEval BA RE R hR a (bandChildKeys_mono i hExt.refines ha) W hW
          (A.test t) (E t)) ((BD.tail a).growth (childReq i π a L) K) := by
    exact (BD.tail a).growthOfBase (childReq i π a R) (childReq_isPrefix i hi π a R) W
        (req_refines_trans
          (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
            (List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨a, bandChildKeys_mono i hExt.refines ha, rfl⟩))) hW)
        ι A E (childReq i π a L) (childReq_isPrefix i hi π a L) K (childReq_ge i π a hExt)
        (hGrowChild a ha)
  unfold TailLabelGrowth at hEx
  let Hch : ∀ a, a ∈ bandChildKeys i L → RateThreshold m :=
    fun a ha => Classical.choose (hEx a ha)
  have hChSpec (a : ℝ) (ha : a ∈ bandChildKeys i L) := Classical.choose_spec (hEx a ha)
  let H : RateThreshold m :=
    ⟨Hre.comparisons ++ ((bandChildKeys i L).attach.flatMap fun s => (Hch s.1 s.2).comparisons)⟩
  have readyRe {t : ι} {u : ℝ} (hr : H.Ready (A.test t).path u) : Hre.Ready (A.test t).path u := by
    intro e he
    exact hr e (List.mem_append_left _ he)
  have readyCh {t : ι} {u : ℝ} {a : ℝ} {ha : a ∈ bandChildKeys i L}
      (hr : H.Ready (A.test t).path u) : (Hch a ha).Ready (A.test t).path u := by
    intro e he
    exact hr e (List.mem_append_right _ (List.mem_flatMap_of_mem
      (List.mem_attach (bandChildKeys i L) ⟨a, ha⟩) he))
  unfold TailLabelGrowth
  refine ⟨H, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hReExpr e he
    · rcases List.mem_flatMap.mp he with ⟨s, _, he⟩
      exact (hChSpec s.1 s.2).1 e he
  · intro t sign j α word hw z hp
    have hz := hp.1.1
    have hα := hp.2
    have hwnd := hp.1.2
    have hr := hwnd.2
    have hs : 0 ≤ (((A.test t).geometry.determination sign j).scale j z).re :=
      (scale_re_positive ((A.test t).onTail _
        (bandEval BA RE R hR W hW (A.test t) (E t)).room).geometry (le_refl j) hz.1).le
    have he : 0 ≤ (A.test t).path.enteringExceptional j :=
      enteringExceptional_nonnegative (A.test t).path j
    by_cases hband : j.val = i.val
    · have hβ : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = i.val := by simpa using hband
      rw [bandEval_jet_re BA RE R hR W hW (E t) sign ⟨j.castSucc, α⟩ word z hβ]
      have hraw :
          ((reEval BA RE R hR W hW (A.test t) (E t)).raw sign ⟨j.castSucc, α⟩).jet word z =
          ((RE.evaluate R hR W
            (req_refines_trans
              (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
                (List.mem_cons_self)) hW)
            (A.test t) (E t)).raw sign ⟨j.castSucc, α⟩).jet word z := by
        simp [reEval]
      rw [hraw]
      exact growth_loosen (hReBelow t sign j α word hw z ⟨⟨hz, hwnd.1, readyRe hr⟩, hα⟩)
        (re_le_bandGrowth BA RE L K) hs he
    · by_cases hlt : i.val < j.val
      · let β : PacketLabel m := ⟨j.castSucc, α⟩
        have hltβ : i.val < β.1.val := by simpa [β] using hlt
        let a : ℝ := β.2 ⟨i.val, hltβ⟩
        by_cases hin : InChild i π a β
        · obtain ⟨haL, childUse⟩ := bandChildDemandAt hα hin
          have haR : a ∈ bandChildKeys i R := bandChildKeys_mono i hExt.refines haL
          have haR' : β.2 ⟨i.val, hltβ⟩ ∈ bandChildKeys i R := haR
          rw [bandEval_jet_child BA RE R hR W hW (E t) sign β word z
            (by simpa [β] using hband) hltβ haR' hin]
          have hpack := hChSpec a haL
          have hineq := hpack.2.1 t sign j α word hw z
            ⟨⟨hz, hwnd.1, readyCh (ha := haL) hr⟩, childUse⟩
          have hsame :
              ((childEval BA RE R hR a (bandChildKeys_mono i hExt.refines haL) W hW
                (A.test t) (E t)).raw sign ⟨j.castSucc, α⟩).jet word z =
              ((childEval BA RE R hR (β.2 ⟨i.val, hltβ⟩) haR' W hW (A.test t) (E t)).raw
                sign β).jet word z := by
            simp [β, a]
          rw [hsame]
          exact growth_loosen hineq (child_le_bandGrowth BA RE L K haL) hs he
        · have hlive : labelLive i π R sign β :=
            bandDemand_live i π hExt.refines hα
          rw [bandEval_jet_zero BA RE R hR W hW (E t) sign β word z
            (by simpa [β] using hband) hltβ hin hlive, logPlusNorm_zero]
          exact add_nonneg
            (mul_nonneg (zero_le_one.trans (one_le_bandGrowth BA RE L K)) hs)
            (mul_nonneg (zero_le_one.trans (one_le_bandGrowth BA RE L K)) he)
      · rw [bandEval_jet_early BA RE R hR W hW (E t) sign ⟨j.castSucc, α⟩ word z
            hband hlt (bandDemand_live i π hExt.refines hα), logPlusNorm_zero]
        exact add_nonneg
          (mul_nonneg (zero_le_one.trans (one_le_bandGrowth BA RE L K)) hs)
          (mul_nonneg (zero_le_one.trans (one_le_bandGrowth BA RE L K)) he)
  · intro t sign j α word hw z hp hα
    have hz := hp.1
    have hwnd := hp.2
    have hr := hwnd.2
    have hs : 0 ≤ (((A.test t).geometry.determination sign j).scale j z).re :=
      (scale_re_positive ((A.test t).onTail _
        (bandEval BA RE R hR W hW (A.test t) (E t)).room).geometry (le_refl j) hz.1).le
    by_cases hband : j.val = i.val
    · have hβ : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = i.val := by simpa using hband
      rw [bandEval_jet_re BA RE R hR W hW (E t) sign ⟨j.castSucc, α⟩ word z hβ]
      have hraw :
          ((reEval BA RE R hR W hW (A.test t) (E t)).raw sign ⟨j.castSucc, α⟩).jet word z =
          ((RE.evaluate R hR W
            (req_refines_trans
              (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
                (List.mem_cons_self)) hW)
            (A.test t) (E t)).raw sign ⟨j.castSucc, α⟩).jet word z := by
        simp [reEval]
      rw [hraw]
      exact growth_loosen_side (hReFringe t sign j α word hw z ⟨hz, hwnd.1, readyRe hr⟩ hα)
        (re_le_bandGrowth BA RE L K) hs
    · by_cases hlt : i.val < j.val
      · let β : PacketLabel m := ⟨j.castSucc, α⟩
        have hltβ : i.val < β.1.val := by simpa [β] using hlt
        let a : ℝ := β.2 ⟨i.val, hltβ⟩
        by_cases hin : InChild i π a β
        · obtain ⟨haL, childUse⟩ := bandChildDemandAt hα hin
          have haR : a ∈ bandChildKeys i R := bandChildKeys_mono i hExt.refines haL
          have haR' : β.2 ⟨i.val, hltβ⟩ ∈ bandChildKeys i R := haR
          rw [bandEval_jet_child BA RE R hR W hW (E t) sign β word z
            (by simpa [β] using hband) hltβ haR' hin]
          have hineq := (hChSpec a haL).2.2 t sign j α word hw z
            ⟨hz, hwnd.1, readyCh (ha := haL) hr⟩ childUse
          have hsame :
              ((childEval BA RE R hR a (bandChildKeys_mono i hExt.refines haL) W hW
                (A.test t) (E t)).raw sign ⟨j.castSucc, α⟩).jet word z =
              ((childEval BA RE R hR (β.2 ⟨i.val, hltβ⟩) haR' W hW (A.test t) (E t)).raw
                sign β).jet word z := by
            simp [β, a]
          rw [hsame]
          exact growth_loosen_side hineq (child_le_bandGrowth BA RE L K haL) hs
        · have hlive : labelLive i π R sign β :=
            bandDemand_live i π hExt.refines hα
          rw [bandEval_jet_zero BA RE R hR W hW (E t) sign β word z
            (by simpa [β] using hband) hltβ hin hlive, logPlusNorm_zero]
          exact mul_nonneg (zero_le_one.trans (one_le_bandGrowth BA RE L K)) hs
      · rw [bandEval_jet_early BA RE R hR W hW (E t) sign ⟨j.castSucc, α⟩ word z
            hband hlt (bandDemand_live i π hExt.refines hα), logPlusNorm_zero]
        exact mul_nonneg (zero_le_one.trans (one_le_bandGrowth BA RE L K)) hs

private def realInf (base : ℝ) (xs : List ℝ) : ℝ :=
  xs.foldl min base

private theorem realInf_le_base (base : ℝ) (xs : List ℝ) : realInf base xs ≤ base := by
  induction xs generalizing base with
  | nil => exact le_rfl
  | cons y ys ih =>
    unfold realInf
    rw [List.foldl_cons]
    exact le_trans (ih _) (min_le_left _ _)

private theorem realInf_le_of_mem (base : ℝ) (xs : List ℝ) {x : ℝ} (hx : x ∈ xs) :
    realInf base xs ≤ x := by
  induction xs generalizing base with
  | nil => cases hx
  | cons y ys ih =>
    unfold realInf
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (realInf_le_base _ _) (min_le_right _ _)
    · exact ih _ hx

private theorem realInf_pos {base : ℝ} {xs : List ℝ} (hb : 0 < base) (hx : ∀ x ∈ xs, 0 < x) :
    0 < realInf base xs := by
  induction xs generalizing base with
  | nil => exact hb
  | cons y ys ih =>
    unfold realInf
    rw [List.foldl_cons]
    exact ih (lt_min hb (hx y (List.mem_cons.mpr (Or.inl rfl))))
      (fun x hxm => hx x (List.mem_cons.mpr (Or.inr hxm)))

private theorem realSup_lt {base : ℝ} {xs : List ℝ} {c : ℝ} (hb : base < c)
    (hx : ∀ x ∈ xs, x < c) : realSup base xs < c := by
  induction xs generalizing base with
  | nil => exact hb
  | cons y ys ih =>
    unfold realSup
    rw [List.foldl_cons]
    exact ih (max_lt hb (hx y (List.mem_cons.mpr (Or.inl rfl))))
      (fun x hxm => hx x (List.mem_cons.mpr (Or.inr hxm)))

private def natSup (base : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl max base

private theorem le_natSup_base (base : ℕ) (xs : List ℕ) : base ≤ natSup base xs := by
  induction xs generalizing base with
  | nil => exact le_rfl
  | cons y ys ih =>
    unfold natSup
    rw [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

private theorem le_natSup_of_mem (base : ℕ) (xs : List ℕ) {x : ℕ} (hx : x ∈ xs) :
    x ≤ natSup base xs := by
  induction xs generalizing base with
  | nil => cases hx
  | cons y ys ih =>
    unfold natSup
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right _ _) (le_natSup_base _ _)
    · exact ih _ hx

private theorem logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z := by
  unfold logPlusNorm
  exact Real.log_nonneg (le_max_left 1 ‖z‖)

private theorem loss_loosen {v F F' O O' P : ℝ} (hv : v ≤ F * P + O) (hF : F ≤ F')
    (hO : O ≤ O') (hP : 0 ≤ P) : v ≤ F' * P + O' :=
  hv.trans (add_le_add (mul_le_mul_of_nonneg_right hF hP) hO)

private theorem lossBudget_nonneg {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : DifferentiatedPacketBounds A E) {t : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    {eta c U : ℝ} (hz : z ∈ ((A.test t).geometry.room sign j).domain)
    (_hL : NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData
      eta c t sign j z U)
    (hsc : ∀ sign' (j' l : Fin m), j' ≤ l →
      z ∈ ((A.test t).geometry.room sign' j').domain →
      |(((A.test t).geometry.determination sign' j').scale l z).re| +
        logPlusNorm (((A.test t).geometry.determination sign' j').scale l z) ≤ eta * U + c) :
    0 ≤ eta * U + c := by
  exact le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _))
    (hsc sign j j le_rfl hz)

private theorem joinBudget_nonneg {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ t, PacketEvaluation C (A.test t)}
    (B : DifferentiatedPacketBounds A E) {t : ι} {j : Fin m} {z : ℂ} {eta c : ℝ}
    (hJ : JoinFactorsBoundedAt A E t j z (eta * (A.test t).path.joinCost j z.re + c))
    {sign : Bool} {l : Fin m} (hl : j < l)
    (hz : z ∈ ((A.test t).geometry.room sign l).domain) :
    0 ≤ eta * (A.test t).path.joinCost j z.re + c := by
  have hsc := hJ.2.2.2 sign l l hl le_rfl hz
  exact le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)) hsc

private theorem cast_raw_tag {g g' : LiftedFunction Tag (n + k)} (h : g = g')
    (r : g.Representative) : g'.tag (h ▸ r) = g.tag r := by
  subst h
  rfl

private theorem cast_raw_domain {g g' : LiftedFunction Tag (n + k)} (h : g = g')
    (r : g.Representative) : g'.domain (h ▸ r) = g.domain r := by
  subst h
  rfl

private theorem cast_raw_value {g g' : LiftedFunction Tag (n + k)} (h : g = g')
    (r : g.Representative) : g'.value (h ▸ r) = g.value r := by
  subst h
  rfl

private theorem liftedDefect_of_jet {g g' : LiftedFunction Tag (n + k)} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (V : LiftedEvaluation g D input)
    (V' : LiftedEvaluation g' D' input) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (z : ℂ) (h : ∀ w y, V.jet w y = V'.jet w y) :
    liftedDefect V word direction z = liftedDefect V' word direction z := by
  cases direction with
  | independent j =>
    simp only [liftedDefect]
    rw [h, h]
  | path =>
    simp only [liftedDefect]
    rw [show V.jet word = V'.jet word from funext (fun y => h word y)]

private def transportSource {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H H' : RateThreshold m} (s : PacketSource E sign j H)
    (hsub : ∀ e ∈ H.comparisons, e ∈ H'.comparisons) : PacketSource E sign j H' where
  mechanism := s.mechanism
  value := s.value
  support := s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv =>
    s.cost_comparison z hz (fun e he => hr e (hsub e he)) hv
  cost_positive := fun z hz hr hv =>
    s.cost_positive z hz (fun e he => hr e (hsub e he)) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z hz (fun e he => hr e (hsub e he))

private theorem packetLabel_child_castSucc (j : Fin m) (α : Space j.val) (c : ℝ)
    (h : j.val + 1 < m) :
    PacketLabel.child j α c =
      ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, Fin.snoc α c⟩ := by
  unfold PacketLabel.child
  congr 1

private theorem inChild_of_transition {i : Fin m} {π : Space i.val} {R : PacketRequest m n k b}
    (hR : PrefixTailRequest i π R) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (hlt : i.val < t.band.val) :
    InChild i π (t.prefixValues ⟨i.val, hlt⟩) ⟨t.band.castSucc, t.prefixValues⟩ := by
  refine ⟨hlt, ?_, rfl⟩
  intro l
  have hl : l.val < t.band.val := lt_trans l.isLt hlt
  have hidx : (⟨l.val, lt_trans l.isLt hlt⟩ : Fin t.band.val) = ⟨l.val, hl⟩ := Fin.ext rfl
  rw [hidx]
  exact (hR.2 t ht).2 ⟨l.val, hl⟩ l.isLt

private theorem transInChild_of_later {i : Fin m} {π : Space i.val} {R : PacketRequest m n k b}
    (hR : PrefixTailRequest i π R) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (hlt : i.val < t.band.val) :
    transInChild i π (t.prefixValues ⟨i.val, hlt⟩) t := by
  refine ⟨hlt, ?_, rfl⟩
  intro l
  have hl : l.val < t.band.val := lt_trans l.isLt hlt
  have hidx : (⟨l.val, lt_trans l.isLt hlt⟩ : Fin t.band.val) = ⟨l.val, hl⟩ := Fin.ext rfl
  rw [hidx]
  exact (hR.2 t ht).2 ⟨l.val, hl⟩ l.isLt

private theorem inChild_label_child {i : Fin m} {π : Space i.val} {a : ℝ} {j : Fin m}
    {α : Space j.val} (h : InChild i π a ⟨j.castSucc, α⟩) (c : ℝ) :
    InChild i π a (PacketLabel.child j α c) := by
  obtain ⟨hlt, hπ, hc⟩ := h
  unfold PacketLabel.child
  refine ⟨Nat.lt_succ_of_lt hlt, ?_, ?_⟩
  · intro l
    have hlj : l.val < j.val := lt_trans l.isLt hlt
    have hl1 : l.val < j.val + 1 := Nat.lt_succ_of_lt hlj
    have hidx : (⟨l.val, lt_trans l.isLt (Nat.lt_succ_of_lt hlt)⟩ : Fin (j.val + 1)) =
        ⟨l.val, hl1⟩ := Fin.ext rfl
    rw [hidx]
    change ((Fin.snoc α c : Fin (j.val + 1) → ℝ) ⟨l.val, hl1⟩) = π l
    rw [snoc_eq_pi α c hlj hl1]
    have hidx2 : (⟨l.val, hlj⟩ : Fin j.val) = ⟨l.val, lt_trans l.isLt hlt⟩ := Fin.ext rfl
    rw [hidx2]
    exact hπ l
  · change ((Fin.snoc α c : Fin (j.val + 1) → ℝ) ⟨i.val, Nat.lt_succ_of_lt hlt⟩) = a
    rw [snoc_eq_pi α c hlt (Nat.lt_succ_of_lt hlt)]
    exact hc

private theorem bandEval_dom_re {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (hband : α.1.val = i.val) :
    (bandEval BA RE R hR W hW T E).domain sign α =
      (reEval BA RE R hR W hW T E).domain sign α := by
  unfold bandEval
  simp only [if_pos hband]

private theorem bandEval_dom_child {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (hband : α.1.val ≠ i.val) (hlt : i.val < α.1.val)
    (ha : α.2 ⟨i.val, hlt⟩ ∈ bandChildKeys i R)
    (hin : InChild i π (α.2 ⟨i.val, hlt⟩) α) :
    (bandEval BA RE R hR W hW T E).domain sign α =
      (childEval BA RE R hR (α.2 ⟨i.val, hlt⟩) ha W hW T E).domain sign α := by
  unfold bandEval
  simp only [if_neg hband, dif_pos hlt, dif_pos hin, dif_pos ha]

private theorem bandEval_lift_re {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (hband : α.1.val = i.val) :
    ((bandEval BA RE R hR W hW T E).raw sign α).lift =
      ((reEval BA RE R hR W hW T E).raw sign α).lift := by
  unfold bandEval
  simp only [dif_pos hband, eqRaw_lift]

private theorem bandEval_lift_child {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (hband : α.1.val ≠ i.val) (hlt : i.val < α.1.val)
    (ha : α.2 ⟨i.val, hlt⟩ ∈ bandChildKeys i R)
    (hin : InChild i π (α.2 ⟨i.val, hlt⟩) α) :
    ((bandEval BA RE R hR W hW T E).raw sign α).lift =
      ((childEval BA RE R hR (α.2 ⟨i.val, hlt⟩) ha W hW T E).raw sign α).lift := by
  unfold bandEval
  simp only [dif_neg hband, dif_pos hlt, dif_pos hin, dif_pos ha, eqRaw_lift, castRaw_lift]

/-- Apply a dependent function at an equal argument, transporting the dependent proof. -/
private theorem dep_app_eq {α : Sort _} {β : α → Sort _} {γ : Sort _}
    (f : (x : α) → β x → γ) {a b : α} (h : a = b) (ha : β a) :
    f b (h ▸ ha) = f a ha := by
  cases h
  rfl

private structure OneSource {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {Ev : ∀ t, PacketEvaluation C (A.test t)} {mem : ι}
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    (B : DifferentiatedPacketBounds A Ev) (L : TailEvalOn S V (Ev mem)) (sign : Bool)
    (j : Fin m) (α : Space j.val) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m) (sourceCount : ℕ)
    (sourcePrecision constant : ℝ) where
  data : TailSourcesOn L sign j α word direction H
  count_le : data.count ≤ sourceCount
  precision_le : ∀ q, sourcePrecision ≤ (data.source q).precision
  prefactor_le : ∀ q, (data.source q).prefactor ≤ constant
  cost_le : ∀ q, sourcePrecision ≤ (data.source q).costLower

/-- A requested root occurrence remains on the original band, with
its owner and background condition. Source: 04-calculus.tex:95–109,356–402. -/
theorem bandPart_requested {i : Fin m} {π : Space i.val} {R : PacketRequest m n k b}
    {sign : Bool} {α : PacketLabel m}
    (used : (tailRequested i π R).RequestedMainLabel sign α) (h : α.1.val = i.val) :
    (bandPart i π R).RequestedMainLabel sign α := by
  rcases used with hl | ⟨v, hv, hb, hs, ha, ho⟩
  · exact Or.inl (Finset.mem_filter.mpr ⟨hl, h⟩)
  · have eq : v.label.1.val = i.val := by rw [ha]; exact h
    exact Or.inr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true eq⟩, hb, hs, ha, ho⟩

/-- An occurrence in a child gives both the child's key and the same
occurrence in its request. Source: 04-calculus.tex:95–109,356–402. -/
theorem bandChild_requested {i : Fin m} {π : Space i.val} {R : PacketRequest m n k b}
    {sign : Bool} {α : PacketLabel m} {a : ℝ} (hi : i.val + 1 < m)
    (used : (tailRequested i π R).RequestedMainLabel sign α) (hin : InChild i π a α) :
    a ∈ bandChildKeys i R ∧
    (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R)).RequestedMainLabel sign α := by
  rcases used with hl | ⟨v, hv, hb, hs, ha, ho⟩
  · have hr := later_label_mem hl hin.1
    exact ⟨key_of_label i π a hr hin, Or.inl (child_label_requested hr hin)⟩
  · have hv' : v ∈ R.domainUses := hv
    have hc : InChild i π a v.label := ha.symm ▸ hin
    exact ⟨key_of_use i π a hv' hb hc,
      Or.inr ⟨v, child_use_requested hv' hb hc, hb, hs, ha, ho⟩⟩

/-- Restrict a point of use to its band without changing the owner
region. Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem bandPart_occurrence {i : Fin m} {π : Space i.val} {R W : PacketRequest m n k b}
    {T : PacketTest F n b W} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (used : T.MainDemandAt (tailRequested i π R) sign α z) (h : α.1.val = i.val) :
    T.MainDemandAt (bandPart i π R) sign α z := by
  rcases used with ⟨j, v, eq, hl, hz⟩ | ⟨v, hv, hb, hs, ha, ho, hz⟩
  · exact Or.inl ⟨j, v, eq, Finset.mem_filter.mpr ⟨hl, h⟩, hz⟩
  · have eq : v.label.1.val = i.val := by rw [ha]; exact h
    exact Or.inr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true eq⟩, hb, hs, ha, ho, hz⟩

/-- The selected child uses precisely the same point of the original
occurrence. Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem bandChild_occurrence {i : Fin m} {π : Space i.val} {R W : PacketRequest m n k b}
    {T : PacketTest F n b W} {sign : Bool} {α : PacketLabel m} {z : ℂ} {a : ℝ}
    (hi : i.val + 1 < m) (used : T.MainDemandAt (tailRequested i π R) sign α z)
    (hin : InChild i π a α) :
    T.MainDemandAt (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R)) sign α z := by
  rcases used with ⟨j, v, eq, hl, hz⟩ | ⟨v, hv, hb, hs, ha, ho, hz⟩
  · exact Or.inl ⟨j, v, eq, child_label_requested (later_label_mem hl hin.1) hin, hz⟩
  · have hv' : v ∈ R.domainUses := hv
    exact Or.inr ⟨v, child_use_requested hv' hb (ha.symm ▸ hin), hb, hs, ha, ho, hz⟩

private theorem requested_live {i : Fin m} {π : Space i.val} {R : PacketRequest m n k b}
    {sign : Bool} {α : PacketLabel m}
    (used : (tailRequested i π R).RequestedMainLabel sign α) : labelLive i π R sign α := by
  rcases used with hl | ⟨v, hv, _, hs, ha, _⟩
  · exact Or.inl hl
  · exact Or.inr ⟨v, hv, hs, ha⟩

private theorem bandChild_loss {i : Fin m} {π : Space i.val} {R W : PacketRequest m n k b}
    {T : PacketTest F n b W} {sign : Bool} {α : PacketLabel m} {z : ℂ} {a : ℝ}
    (hi : i.val + 1 < m) (used : T.MainLossDemandAt (tailRequested i π R) sign α z)
    (hin : InChild i π a α) :
    T.MainLossDemandAt (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R)) sign α z := by
  rcases used with hu | ⟨h, hl⟩
  · exact Or.inl (bandChild_occurrence hi hu hin)
  · exact Or.inr ⟨h, child_label_requested (later_label_mem hl hin.1) hin⟩


/-- Assemble full band bounds from the same explicit root and child bounds.
The thresholds include all child comparisons. Each source term keeps its
cutoff and cost on the indicated part of the working interval.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–390. -/
def bandBoundsFromInputs {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (W : PacketRequest m n k b) (hW : (bandDemand BA RE R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (Bre : TailBoundsOn (bandPart i π R) BA.atlas A E B
      (fun a => reEval BA RE R hR W hW (A.test a) (E a)))
    (Bch : ∀ a (ha : a ∈ bandChildKeys i R),
      TailBoundsOn (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R))
        (BD.tail a).atlas A E B
        (fun t => childEval BA RE R hR a ha W hW (A.test t) (E t))) :
    TailBoundsOn (tailRequested i π R) BA.atlas A E B
      (fun a => bandEval BA RE R hR W hW (A.test a) (E a)) := by
  let childConst := (bandChildKeys i R).attach.map fun s => (Bch s.1 s.2).constant
  let childLossF := (bandChildKeys i R).attach.map fun s => (Bch s.1 s.2).lossFactor
  let childLossO := (bandChildKeys i R).attach.map fun s => (Bch s.1 s.2).lossOffset
  let childCount := (bandChildKeys i R).attach.map fun s => (Bch s.1 s.2).sourceCount
  let childPrec := (bandChildKeys i R).attach.map fun s => (Bch s.1 s.2).sourcePrecision
  let childTrans := (bandChildKeys i R).attach.map fun s => (Bch s.1 s.2).transitionConstant
  let bConst : ℝ := realSup (max 1 Bre.constant) childConst
  let bLossF : ℝ := realSup Bre.lossFactor childLossF
  let bLossO : ℝ := realSup Bre.lossOffset childLossO
  let bCount : ℕ := natSup Bre.sourceCount childCount
  let bPrec : ℝ := realInf Bre.sourcePrecision childPrec
  let tConst : ℝ := realSup (max 1 Bre.transitionConstant) childTrans
  let Hlab : RateThreshold m :=
    ⟨B.threshold.comparisons ++ Bre.threshold.comparisons ++
      ((bandChildKeys i R).attach.flatMap fun s => (Bch s.1 s.2).threshold.comparisons)⟩
  let Htrans : RateThreshold m :=
    ⟨Bre.transitionThreshold.comparisons ++
      ((bandChildKeys i R).attach.flatMap fun s =>
        (Bch s.1 s.2).transitionThreshold.comparisons)⟩
  have hconstRe : Bre.constant ≤ bConst :=
    le_trans (le_max_right _ _) (le_realSup_base _ _)
  have hconstCh (a : ℝ) (ha : a ∈ bandChildKeys i R) : (Bch a ha).constant ≤ bConst :=
    le_realSup_of_mem _ _ (List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ ⟨a, ha⟩, rfl⟩)
  have hlossFRe : Bre.lossFactor ≤ bLossF := le_realSup_base _ _
  have hlossFCh (a : ℝ) (ha : a ∈ bandChildKeys i R) : (Bch a ha).lossFactor ≤ bLossF :=
    le_realSup_of_mem _ _ (List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ ⟨a, ha⟩, rfl⟩)
  have hlossORe : Bre.lossOffset ≤ bLossO := le_realSup_base _ _
  have hlossOCh (a : ℝ) (ha : a ∈ bandChildKeys i R) : (Bch a ha).lossOffset ≤ bLossO :=
    le_realSup_of_mem _ _ (List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ ⟨a, ha⟩, rfl⟩)
  have htransRe : Bre.transitionConstant ≤ tConst :=
    le_trans (le_max_right _ _) (le_realSup_base _ _)
  have htransCh (a : ℝ) (ha : a ∈ bandChildKeys i R) :
      (Bch a ha).transitionConstant ≤ tConst :=
    le_realSup_of_mem _ _ (List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ ⟨a, ha⟩, rfl⟩)
  have hconstPos : 0 < bConst :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_realSup_base _ _)
  have readyLabRe {mem : ι} {u : ℝ} (hr : Hlab.Ready (A.test mem).path u) :
      Bre.threshold.Ready (A.test mem).path u := by
    intro e he
    exact hr e (List.mem_append_left _ (List.mem_append_right _ he))
  have readyLabCh (a : ℝ) (ha : a ∈ bandChildKeys i R) {mem : ι} {u : ℝ}
      (hr : Hlab.Ready (A.test mem).path u) : (Bch a ha).threshold.Ready (A.test mem).path u := by
    intro e he
    exact hr e (List.mem_append_right _ (List.mem_flatMap_of_mem
      (List.mem_attach (bandChildKeys i R) ⟨a, ha⟩) he))
  have readyTransRe {mem : ι} {u : ℝ} (hr : Htrans.Ready (A.test mem).path u) :
      Bre.transitionThreshold.Ready (A.test mem).path u := by
    intro e he
    exact hr e (List.mem_append_left _ he)
  have readyTransCh (a : ℝ) (ha : a ∈ bandChildKeys i R) {mem : ι} {u : ℝ}
      (hr : Htrans.Ready (A.test mem).path u) :
      (Bch a ha).transitionThreshold.Ready (A.test mem).path u := by
    intro e he
    exact hr e (List.mem_append_right _ (List.mem_flatMap_of_mem
      (List.mem_attach (bandChildKeys i R) ⟨a, ha⟩) he))
  have hsubRe : ∀ e ∈ Bre.threshold.comparisons, e ∈ Hlab.comparisons :=
    fun e he => List.mem_append_left _ (List.mem_append_right _ he)
  have hsubCh (a : ℝ) (ha : a ∈ bandChildKeys i R) :
      ∀ e ∈ (Bch a ha).threshold.comparisons, e ∈ Hlab.comparisons :=
    fun e he => List.mem_append_right _ (List.mem_flatMap_of_mem
      (List.mem_attach (bandChildKeys i R) ⟨a, ha⟩) he)
  let Lev (mem : ι) := bandEval BA RE R hR W hW (A.test mem) (E mem)
  have covered (mem : ι) (sign : Bool) (α : PacketLabel m) (z : ℂ)
      (hw : ((A.test mem).onTail (tailRequested i π R) (Lev mem).room).InWindow Hlab z.re)
      (used : (A.test mem).MainDemandAt (tailRequested i π R) sign α z) :
      z ∈ (Lev mem).domain sign α := by
    change z ∈ (bandEval BA RE R hR W hW (A.test mem) (E mem)).domain sign α
    by_cases hband : α.1.val = i.val
    · rw [bandEval_dom_re BA RE R hR W hW (E mem) sign α hband]
      exact Bre.coverage mem sign α z ⟨hw.1, readyLabRe hw.2⟩ (bandPart_occurrence used hband)
    · have live := requested_live used.requestedMainLabel
      by_cases hlt : i.val < α.1.val
      · let a := α.2 ⟨i.val, hlt⟩
        by_cases hin : InChild i π a α
        · have ha := (bandChild_requested hi used.requestedMainLabel hin).1
          rw [bandEval_dom_child BA RE R hR W hW (E mem) sign α hband hlt ha hin]
          exact (Bch a ha).coverage mem sign α z ⟨hw.1, readyLabCh a ha hw.2⟩
            (bandChild_occurrence hi used hin)
        · dsimp [a] at hin
          simp only [bandEval, if_neg hband, dif_pos hlt, dif_neg hin, dif_pos live, Set.mem_univ]
      · simp only [bandEval, if_neg hband, dif_neg hlt, dif_pos live, Set.mem_univ]
  let one (mem : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (hα : (tailRequested i π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (word : List (ComplexDerivativeSlot (n + k)))
      (hw : word ∈ (tailRequested i π R).derivatives) (direction : DefectDirection (n + k)) :
      OneSource B (Lev mem) sign j α word direction Hlab bCount bPrec bConst := by
    by_cases hj : j.val = i.val
    · have hβ : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = i.val := by simpa using hj
      have hαD := bandPart_requested hα hβ
      have hwR : word ∈ R.derivatives := by simpa [tailRequested] using hw
      have hwD : word ∈ (bandPart i π R).derivatives := by
        simpa [bandPart, tailRequested] using hwR
      let src := Bre.sources mem sign j α hαD word hwD direction
      exact {
        data := {
          count := src.count
          cutoff := src.cutoff
          source := fun q => transportSource (src.source q) hsubRe
          domain := fun z hz => covered mem sign _ z hz.1.2
            (PacketTest.mainDemandAt_mono ((A.test mem).ownerRegion_onTail_subset (Lev mem).room) hz.2)
          exact_sum := by
            intro z hz
            rw [liftedDefect_of_jet ((Lev mem).raw sign ⟨j.castSucc, α⟩)
              ((reEval BA RE R hR W hW (A.test mem) (E mem)).raw sign ⟨j.castSucc, α⟩)
              word direction z (fun w y => bandEval_jet_re BA RE R hR W hW (E mem) sign
                ⟨j.castSucc, α⟩ w y hβ)]
            exact src.exact_sum z ⟨⟨hz.1.1, hz.1.2.1, readyLabRe hz.1.2.2⟩,
              bandPart_occurrence hz.2 hβ⟩
          root_count := src.root_count }
        count_le := le_trans (Bre.source_count mem sign j α hαD word hwD direction)
          (le_natSup_base _ _)
        precision_le := fun q => le_trans (realInf_le_base _ _) (Bre.source_precision mem sign j α
          hαD word hwD direction q)
        prefactor_le := fun q => le_trans (Bre.source_prefactor mem sign j α hαD word hwD
          direction q) hconstRe
        cost_le := fun q => le_trans (realInf_le_base _ _) (Bre.source_cost mem sign j α hαD
          word hwD direction q) }
    · by_cases hlt : i.val < j.val
      · let β : PacketLabel m := ⟨j.castSucc, α⟩
        have hltβ : i.val < β.1.val := by simpa [β] using hlt
        let a : ℝ := β.2 ⟨i.val, hltβ⟩
        by_cases hin : InChild i π a β
        · have ha : a ∈ bandChildKeys i R := (bandChild_requested hi hα hin).1
          have ha' : β.2 ⟨i.val, hltβ⟩ ∈ bandChildKeys i R := ha
          have hlab := (bandChild_requested hi hα hin).2
          have hwC : word ∈ (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a)
              (childReq i π a R)).derivatives := by simpa [tailRequested, childReq] using hw
          let src := (Bch a ha).sources mem sign j α hlab word hwC direction
          exact {
            data := {
              count := src.count
              cutoff := src.cutoff
              source := fun q => transportSource (src.source q) (hsubCh a ha)
              domain := fun z hz => covered mem sign _ z hz.1.2
                (PacketTest.mainDemandAt_mono ((A.test mem).ownerRegion_onTail_subset (Lev mem).room) hz.2)
              exact_sum := by
                intro z hz
                rw [liftedDefect_of_jet ((Lev mem).raw sign β)
                  ((childEval BA RE R hR a ha W hW (A.test mem) (E mem)).raw sign β)
                  word direction z (fun w y => by
                    simpa [β, a] using bandEval_jet_child BA RE R hR W hW (E mem) sign β w y
                      (by simpa [β] using hj) hltβ ha' hin)]
                exact src.exact_sum z ⟨⟨hz.1.1, hz.1.2.1, readyLabCh a ha hz.1.2.2⟩,
                  bandChild_occurrence hi hz.2 hin⟩
              root_count := src.root_count }
            count_le := le_trans ((Bch a ha).source_count mem sign j α hlab word hwC direction)
              (le_natSup_of_mem _ _ (List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ ⟨a, ha⟩, rfl⟩))
            precision_le := fun q => le_trans
              (realInf_le_of_mem _ _ (List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ ⟨a, ha⟩, rfl⟩))
              ((Bch a ha).source_precision mem sign j α hlab word hwC direction q)
            prefactor_le := fun q => le_trans
              ((Bch a ha).source_prefactor mem sign j α hlab word hwC direction q) (hconstCh a ha)
            cost_le := fun q => le_trans
              (realInf_le_of_mem _ _ (List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ ⟨a, ha⟩, rfl⟩))
              ((Bch a ha).source_cost mem sign j α hlab word hwC direction q) }
        · have hlive : labelLive i π R sign β := requested_live hα
          exact {
            data := {
              count := 0
              cutoff := Fin.elim0
              source := fun q => q.elim0
              domain := fun z hz => covered mem sign _ z hz.1.2
                (PacketTest.mainDemandAt_mono ((A.test mem).ownerRegion_onTail_subset (Lev mem).room) hz.2)
              exact_sum := by
                intro z _hz
                have hjetfn : ∀ w,
                    ((Lev mem).raw sign ⟨j.castSucc, α⟩).jet w = fun _ => (0 : ℂ) :=
                  fun w => funext fun y => by
                    simpa [β] using bandEval_jet_zero BA RE R hR W hW (E mem) sign β w y
                      (by simpa [β] using hj) hltβ hin hlive
                cases direction <;> simp [liftedDefect, hjetfn]
              root_count := fun _ => rfl }
            count_le := Nat.zero_le _
            precision_le := fun q => q.elim0
            prefactor_le := fun q => q.elim0
            cost_le := fun q => q.elim0 }
      · have live := requested_live hα
        exact {
          data := {
            count := 0
            cutoff := Fin.elim0
            source := fun q => q.elim0
            domain := fun z hz => covered mem sign _ z hz.1.2
              (PacketTest.mainDemandAt_mono ((A.test mem).ownerRegion_onTail_subset (Lev mem).room) hz.2)
            exact_sum := by
              intro z _
              have hjetfn : ∀ w,
                  ((Lev mem).raw sign ⟨j.castSucc, α⟩).jet w = fun _ => (0 : ℂ) :=
                fun w => funext fun y => bandEval_jet_early BA RE R hR W hW (E mem)
                  sign ⟨j.castSucc, α⟩ w y hj hlt live
              cases direction <;> simp [liftedDefect, hjetfn]
            root_count := fun _ => rfl }
          count_le := Nat.zero_le _
          precision_le := fun q => q.elim0
          prefactor_le := fun q => q.elim0
          cost_le := fun q => q.elim0 }
  exact {
    constant := bConst
    constant_positive := hconstPos
    threshold := Hlab
    threshold_expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact B.threshold_expressions e he
        · exact Bre.threshold_expressions e he
      · rcases List.mem_flatMap.mp he with ⟨s, _, he⟩
        exact (Bch s.1 s.2).threshold_expressions e he
    threshold_base := fun e he => List.mem_append_left _ (List.mem_append_left _ he)
    cap_control := Bre.cap_control
    coverage := covered
    growth := by
      intro mem sign j α word hw z hp
      have hz := hp.1.1
      have hα := hp.2
      have wnd := hp.1.2
      have hs : 0 ≤ (((A.test mem).geometry.determination sign j).scale j z).re :=
        (scale_re_positive ((A.test mem).onTail _ (Lev mem).room).geometry le_rfl hz.1).le
      have he : 0 ≤ (A.test mem).path.enteringExceptional j :=
        enteringExceptional_nonnegative (A.test mem).path j
      by_cases hj : j.val = i.val
      · have hβ : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = i.val := by simpa using hj
        rw [bandEval_jet_re BA RE R hR W hW (E mem) sign ⟨j.castSucc, α⟩ word z hβ]
        have hαD := bandPart_occurrence hα hβ
        have hwD : word ∈ (bandPart i π R).derivatives := by
          simpa [bandPart, tailRequested] using hw
        exact growth_loosen (Bre.growth mem sign j α word hwD z
          ⟨⟨hz, wnd.1, readyLabRe wnd.2⟩, hαD⟩)
          hconstRe hs he
      · by_cases hlt : i.val < j.val
        · let β : PacketLabel m := ⟨j.castSucc, α⟩
          have hltβ : i.val < β.1.val := by simpa [β] using hlt
          let a : ℝ := β.2 ⟨i.val, hltβ⟩
          by_cases hin : InChild i π a β
          · have ha := (bandChild_requested hi hα.requestedMainLabel hin).1
            have ha' : β.2 ⟨i.val, hltβ⟩ ∈ bandChildKeys i R := ha
            rw [bandEval_jet_child BA RE R hR W hW (E mem) sign β word z
              (by simpa [β] using hj) hltβ ha' hin]
            have hlab := bandChild_occurrence hi hα hin
            have hwC : word ∈ (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a)
                (childReq i π a R)).derivatives := by simpa [tailRequested, childReq] using hw
            have hsame :
                ((childEval BA RE R hR a ha W hW (A.test mem) (E mem)).raw sign
                  ⟨j.castSucc, α⟩).jet word z =
                ((childEval BA RE R hR (β.2 ⟨i.val, hltβ⟩) ha' W hW (A.test mem) (E mem)).raw
                  sign β).jet word z := by simp [β, a]
            rw [hsame]
            exact growth_loosen ((Bch a ha).growth mem sign j α word hwC z
              ⟨⟨hz, wnd.1, readyLabCh a ha wnd.2⟩, hlab⟩) (hconstCh a ha) hs he
          · have hlive : labelLive i π R sign β := requested_live hα.requestedMainLabel
            rw [bandEval_jet_zero BA RE R hR W hW (E mem) sign β word z
              (by simpa [β] using hj) hltβ hin hlive, logPlusNorm_zero]
            exact add_nonneg (mul_nonneg hconstPos.le hs) (mul_nonneg hconstPos.le he)
        · rw [bandEval_jet_early BA RE R hR W hW (E mem) sign ⟨j.castSucc, α⟩ word z
            hj hlt (requested_live hα.requestedMainLabel), logPlusNorm_zero]
          exact add_nonneg (mul_nonneg hconstPos.le hs) (mul_nonneg hconstPos.le he)
    side_growth := by
      intro mem sign j α word hw z hp hα
      have hz := hp.1
      have wnd := hp.2
      have hs : 0 ≤ (((A.test mem).geometry.determination sign j).scale j z).re :=
        (scale_re_positive ((A.test mem).onTail _ (Lev mem).room).geometry le_rfl hz.1).le
      by_cases hj : j.val = i.val
      · have hβ : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = i.val := by simpa using hj
        rw [bandEval_jet_re BA RE R hR W hW (E mem) sign ⟨j.castSucc, α⟩ word z hβ]
        have hαD := bandPart_occurrence hα hβ
        have hwD : word ∈ (bandPart i π R).derivatives := by
          simpa [bandPart, tailRequested] using hw
        exact growth_loosen_side (Bre.side_growth mem sign j α word hwD z
          ⟨hz, wnd.1, readyLabRe wnd.2⟩ hαD)
          hconstRe hs
      · by_cases hlt : i.val < j.val
        · let β : PacketLabel m := ⟨j.castSucc, α⟩
          have hltβ : i.val < β.1.val := by simpa [β] using hlt
          let a : ℝ := β.2 ⟨i.val, hltβ⟩
          by_cases hin : InChild i π a β
          · have ha := (bandChild_requested hi hα.requestedMainLabel hin).1
            have ha' : β.2 ⟨i.val, hltβ⟩ ∈ bandChildKeys i R := ha
            rw [bandEval_jet_child BA RE R hR W hW (E mem) sign β word z
              (by simpa [β] using hj) hltβ ha' hin]
            have hlab := bandChild_occurrence hi hα hin
            have hwC : word ∈ (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a)
                (childReq i π a R)).derivatives := by simpa [tailRequested, childReq] using hw
            have hsame :
                ((childEval BA RE R hR a ha W hW (A.test mem) (E mem)).raw sign
                  ⟨j.castSucc, α⟩).jet word z =
                ((childEval BA RE R hR (β.2 ⟨i.val, hltβ⟩) ha' W hW (A.test mem) (E mem)).raw
                  sign β).jet word z := by simp [β, a]
            rw [hsame]
            exact growth_loosen_side ((Bch a ha).side_growth mem sign j α word hwC z
              ⟨hz, wnd.1, readyLabCh a ha wnd.2⟩ hlab) (hconstCh a ha) hs
          · have hlive : labelLive i π R sign β := requested_live hα.requestedMainLabel
            rw [bandEval_jet_zero BA RE R hR W hW (E mem) sign β word z
              (by simpa [β] using hj) hltβ hin hlive, logPlusNorm_zero]
            exact mul_nonneg hconstPos.le hs
        · rw [bandEval_jet_early BA RE R hR W hW (E mem) sign ⟨j.castSucc, α⟩ word z
            hj hlt (requested_live hα.requestedMainLabel), logPlusNorm_zero]
          exact mul_nonneg hconstPos.le hs
    safe_columns := by
      intro mem u hcol sign j α word hw z hp point
      have hα := hp.2
      have hz := hp.1.1
      have wnd := hp.1.2
      have hs : 0 ≤ (((A.test mem).geometry.determination sign j).scale j z).re :=
        (scale_re_positive ((A.test mem).onTail _ (Lev mem).room).geometry le_rfl hz.1).le
      by_cases hj : j.val = i.val
      · have hβ : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = i.val := by simpa using hj
        rw [bandEval_jet_re BA RE R hR W hW (E mem) sign ⟨j.castSucc, α⟩ word z hβ]
        have hαD := bandPart_occurrence hα hβ
        have hwD : word ∈ (bandPart i π R).derivatives := by
          simpa [bandPart, tailRequested] using hw
        exact growth_loosen_side (Bre.safe_columns mem u hcol sign j α word hwD z
          ⟨⟨hz, wnd.1, readyLabRe wnd.2⟩, hαD⟩ point)
          hconstRe hs
      · by_cases hlt : i.val < j.val
        · let β : PacketLabel m := ⟨j.castSucc, α⟩
          have hltβ : i.val < β.1.val := by simpa [β] using hlt
          let a : ℝ := β.2 ⟨i.val, hltβ⟩
          by_cases hin : InChild i π a β
          · have ha := (bandChild_requested hi hα.requestedMainLabel hin).1
            have ha' : β.2 ⟨i.val, hltβ⟩ ∈ bandChildKeys i R := ha
            rw [bandEval_jet_child BA RE R hR W hW (E mem) sign β word z
              (by simpa [β] using hj) hltβ ha' hin]
            have hlab := bandChild_occurrence hi hα hin
            have hwC : word ∈ (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a)
                (childReq i π a R)).derivatives := by simpa [tailRequested, childReq] using hw
            have hsame :
                ((childEval BA RE R hR a ha W hW (A.test mem) (E mem)).raw sign
                  ⟨j.castSucc, α⟩).jet word z =
                ((childEval BA RE R hR (β.2 ⟨i.val, hltβ⟩) ha' W hW (A.test mem) (E mem)).raw
                  sign β).jet word z := by simp [β, a]
            rw [hsame]
            exact growth_loosen_side ((Bch a ha).safe_columns mem u hcol sign j α word hwC z
              ⟨⟨hz, wnd.1, readyLabCh a ha wnd.2⟩, hlab⟩ point) (hconstCh a ha) hs
          · have hlive : labelLive i π R sign β := requested_live hα.requestedMainLabel
            rw [bandEval_jet_zero BA RE R hR W hW (E mem) sign β word z
              (by simpa [β] using hj) hltβ hin hlive, logPlusNorm_zero]
            exact mul_nonneg hconstPos.le hs
        · rw [bandEval_jet_early BA RE R hR W hW (E mem) sign ⟨j.castSucc, α⟩ word z
            hj hlt (requested_live hα.requestedMainLabel), logPlusNorm_zero]
          exact mul_nonneg hconstPos.le hs
    sourceCount := bCount
    sourcePrecision := bPrec
    sourcePrecision_positive := realInf_pos Bre.sourcePrecision_positive
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
        exact (Bch s.1 s.2).sourcePrecision_positive)
    sources := fun mem sign j α hα word hw direction =>
      (one mem sign j α hα word hw direction).data
    source_count := fun mem sign j α hα word hw direction =>
      (one mem sign j α hα word hw direction).count_le
    source_precision := fun mem sign j α hα word hw direction q =>
      (one mem sign j α hα word hw direction).precision_le q
    source_prefactor := fun mem sign j α hα word hw direction q =>
      (one mem sign j α hα word hw direction).prefactor_le q
    source_cost := fun mem sign j α hα word hw direction q =>
      (one mem sign j α hα word hw direction).cost_le q
    lossFactor := bLossF
    lossFactor_nonnegative := Bre.lossFactor_nonnegative.trans (le_realSup_base _ _)
    lossOffset := bLossO
    lossOffset_nonnegative := Bre.lossOffset_nonnegative.trans (le_realSup_base _ _)
    losses := by
      intro eta c hEta hc mem sign j z U hz hL hsc sign' α hα word hw hzdoml
      have hP := lossBudget_nonneg B hz hL hsc
      by_cases hband : α.1.val = i.val
      · rw [bandEval_jet_re BA RE R hR W hW (E mem) sign' α word z hband]
        have hz' : z ∈ (reEval BA RE R hR W hW (A.test mem) (E mem)).lossDomain sign' α := by
          unfold TailEvalOn.lossDomain at hzdoml ⊢
          rw [bandEval_dom_re BA RE R hR W hW (E mem) sign' α hband] at hzdoml
          exact hzdoml
        have hαD : (A.test mem).MainLossDemandAt (bandPart i π R) sign' α z :=
          Or.inl (bandPart_occurrence (hα.resolve_right (fun he => i.isLt.ne
            (hband.symm.trans he.1))) hband)
        have hwD : word ∈ (bandPart i π R).derivatives := by
          simpa [bandPart, tailRequested] using hw
        exact loss_loosen (Bre.losses eta c hEta hc mem sign j z U
          hz hL hsc sign' α hαD word hwD hz')
          hlossFRe hlossORe hP
      · by_cases hlt : i.val < α.1.val
        · let a : ℝ := α.2 ⟨i.val, hlt⟩
          by_cases hin : InChild i π a α
          · have ha := (bandChild_requested hi hα.requestedMainLabel hin).1
            rw [bandEval_jet_child BA RE R hR W hW (E mem) sign' α word z hband hlt ha hin]
            have hz' : z ∈ (childEval BA RE R hR a ha W hW (A.test mem) (E mem)).lossDomain
                sign' α := by
              unfold TailEvalOn.lossDomain at hzdoml ⊢
              rw [bandEval_dom_child BA RE R hR W hW (E mem) sign' α hband hlt ha hin] at hzdoml
              exact hzdoml
            have hlab := bandChild_loss hi hα hin
            have hwC : word ∈ (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a)
                (childReq i π a R)).derivatives := by simpa [tailRequested, childReq] using hw
            exact loss_loosen ((Bch a ha).losses eta c hEta hc mem sign j z U
              hz hL hsc sign' α hlab word hwC hz')
              (hlossFCh a ha) (hlossOCh a ha) hP
          · have hlive : labelLive i π R sign' α := requested_live hα.requestedMainLabel
            rw [bandEval_jet_zero BA RE R hR W hW (E mem) sign' α word z hband hlt hin hlive,
              logPlusNorm_zero]
            exact add_nonneg (mul_nonneg (Bre.lossFactor_nonnegative.trans (le_realSup_base _ _))
              hP) (Bre.lossOffset_nonnegative.trans (le_realSup_base _ _))
        · rw [bandEval_jet_early BA RE R hR W hW (E mem) sign' α word z hband hlt
            (requested_live hα.requestedMainLabel), logPlusNorm_zero]
          exact add_nonneg (mul_nonneg (Bre.lossFactor_nonnegative.trans (le_realSup_base _ _))
            hP) (Bre.lossOffset_nonnegative.trans (le_realSup_base _ _))
    join_losses := by
      intro eta c hEta hc mem j z hJ sign l α hl hα word hw hz hzdom
      have hP := joinBudget_nonneg B hJ hl hz
      by_cases hband : (⟨l.castSucc, α⟩ : PacketLabel m).1.val = i.val
      · rw [bandEval_jet_re BA RE R hR W hW (E mem) sign ⟨l.castSucc, α⟩ word z hband]
        have hz' : z ∈ (reEval BA RE R hR W hW (A.test mem) (E mem)).domain sign
            ⟨l.castSucc, α⟩ := by
          rw [← bandEval_dom_re BA RE R hR W hW (E mem) sign ⟨l.castSucc, α⟩ hband]
          exact hzdom
        have hαD := bandPart_occurrence hα hband
        have hwD : word ∈ (bandPart i π R).derivatives := by
          simpa [bandPart, tailRequested] using hw
        exact loss_loosen (Bre.join_losses eta c hEta hc mem j z
          hJ sign l α hl hαD word hwD hz hz')
          hlossFRe hlossORe hP
      · by_cases hlt : i.val < l.val
        · let β : PacketLabel m := ⟨l.castSucc, α⟩
          have hltβ : i.val < β.1.val := by simpa [β] using hlt
          let a : ℝ := β.2 ⟨i.val, hltβ⟩
          by_cases hin : InChild i π a β
          · have ha := (bandChild_requested hi hα.requestedMainLabel hin).1
            have ha' : β.2 ⟨i.val, hltβ⟩ ∈ bandChildKeys i R := ha
            rw [bandEval_jet_child BA RE R hR W hW (E mem) sign β word z
              (by simpa [β] using hband) hltβ ha' hin]
            have hz' : z ∈ (childEval BA RE R hR a ha W hW (A.test mem) (E mem)).domain
                sign β := by
              have hdom := bandEval_dom_child BA RE R hR W hW (E mem) sign β
                (by simpa [β] using hband) hltβ ha' hin
              rw [← hdom]
              simpa [β] using hzdom
            have hlab := bandChild_occurrence hi hα hin
            have hwC : word ∈ (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a)
                (childReq i π a R)).derivatives := by simpa [tailRequested, childReq] using hw
            have hsame :
                ((childEval BA RE R hR a ha W hW (A.test mem) (E mem)).raw sign
                  ⟨l.castSucc, α⟩).jet word z =
                ((childEval BA RE R hR (β.2 ⟨i.val, hltβ⟩) ha' W hW (A.test mem) (E mem)).raw
                  sign β).jet word z := by simp [β, a]
            rw [hsame]
            exact loss_loosen ((Bch a ha).join_losses eta c hEta hc mem j z
              hJ sign l α hl hlab word hwC hz
              (by simpa [β] using hz')) (hlossFCh a ha) (hlossOCh a ha) hP
          · have hlive : labelLive i π R sign β := requested_live hα.requestedMainLabel
            rw [bandEval_jet_zero BA RE R hR W hW (E mem) sign β word z
              (by simpa [β] using hband) hltβ hin hlive, logPlusNorm_zero]
            exact add_nonneg (mul_nonneg (Bre.lossFactor_nonnegative.trans (le_realSup_base _ _))
              hP) (Bre.lossOffset_nonnegative.trans (le_realSup_base _ _))
        · rw [bandEval_jet_early BA RE R hR W hW (E mem) sign ⟨l.castSucc, α⟩ word z
            hband hlt (requested_live hα.requestedMainLabel), logPlusNorm_zero]
          exact add_nonneg (mul_nonneg (Bre.lossFactor_nonnegative.trans (le_realSup_base _ _))
            hP) (Bre.lossOffset_nonnegative.trans (le_realSup_base _ _))
    transitionThreshold := Htrans
    transitionThreshold_expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact Bre.transitionThreshold_expressions e he
      · rcases List.mem_flatMap.mp he with ⟨s, _, he⟩
        exact (Bch s.1 s.2).transitionThreshold_expressions e he
    transitionConstant := tConst
    transition := by
      intro t ht
      have htR : t ∈ R.transitions := by simpa [tailRequested] using ht
      by_cases hband : t.band = i
      · have htD : t ∈ (bandPart i π R).transitions := by
          change t ∈ R.transitions.filter (fun t => decide (t.band = i))
          exact List.mem_filter.mpr ⟨htR, decide_eq_true hband⟩
        let Tr := Bre.transition t htD
        refine {
          truncation := Tr.truncation
          truncation_terms := Tr.truncation_terms
          remainder := Tr.remainder
          local_remainder := ?_
          estimate := ?_ }
        · intro mem z hz
          obtain ⟨neigh, parent, childRep, rate, hopen, hzW, hWp, htagP, hch, hWr, htagR, heq⟩ :=
            Tr.local_remainder mem z ⟨hz.1, hz.2.1, readyTransRe hz.2.2⟩
          refine ⟨neigh, parent, childRep, rate, hopen, hzW, hWp, htagP, ?_, hWr, htagR, heq⟩
          intro b
          refine ⟨(hch b).1, ?_⟩
          have hj1 : t.band.val + 1 < m := by simpa [hband] using hi
          have hlab := packetLabel_child_castSucc t.band t.prefixValues b.val hj1
          let j1 : Fin m := ⟨t.band.val + 1, hj1⟩
          calc
            (BA.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues b.val)).tag (childRep b)
              = ((reEval BA RE R hR W hW (A.test mem) (E mem)).raw t.sign
                  (PacketLabel.child t.band t.prefixValues b.val)).lift := (hch b).2
            _ = ((reEval BA RE R hR W hW (A.test mem) (E mem)).raw t.sign
                  ⟨j1.castSucc, Fin.snoc t.prefixValues b.val⟩).lift := by rw [hlab]
            _ = (E mem).lift t.sign j1 :=
                (reEval BA RE R hR W hW (A.test mem) (E mem)).lift t.sign j1
                  (Fin.snoc t.prefixValues b.val)
            _ = ((bandEval BA RE R hR W hW (A.test mem) (E mem)).raw t.sign
                  ⟨j1.castSucc, Fin.snoc t.prefixValues b.val⟩).lift :=
                ((bandEval BA RE R hR W hW (A.test mem) (E mem)).lift t.sign j1
                  (Fin.snoc t.prefixValues b.val)).symm
            _ = ((bandEval BA RE R hR W hW (A.test mem) (E mem)).raw t.sign
                  (PacketLabel.child t.band t.prefixValues b.val)).lift := by rw [hlab]
        · intro mem word hw z hz
          have hwD : word ∈ (bandPart i π R).derivatives := by
            simpa [bandPart, tailRequested] using hw
          exact (Tr.estimate mem word hwD z ⟨hz.1, hz.2.1, readyTransRe hz.2.2⟩).trans
            (mul_le_mul_of_nonneg_right htransRe (Real.exp_pos _).le)
      · have hlt : i.val < t.band.val := by
          have hle : i.val ≤ t.band.val := (Fin.le_def).mp ((hR.2 t htR).1)
          have hne : t.band.val ≠ i.val := by
            intro hv
            exact hband (Fin.ext hv)
          omega
        let a : ℝ := t.prefixValues ⟨i.val, hlt⟩
        have ha : a ∈ bandChildKeys i R :=
          (bandChildKeys_mem_iff i R a).2 (Or.inr (Or.inl ⟨t, htR, hlt, rfl⟩))
        have hIn := inChild_of_transition hR htR hlt
        have htChild : t ∈ (childReq i π a R).transitions :=
          List.mem_filter.mpr ⟨htR, decide_eq_true (transInChild_of_later hR htR hlt)⟩
        have htC : t ∈ (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a)
            (childReq i π a R)).transitions := by simpa [tailRequested] using htChild
        let Tr := (Bch a ha).transition t htC
        let hrawP : (BD.tail a).atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
            BA.atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
          (BA.child_raw t.sign a ⟨t.band.castSucc, t.prefixValues⟩ hIn).symm
        let trunc : PrefixTruncation BA.atlas.tree t.sign t.band t.prefixValues t.budget := {
          cutoff := Tr.truncation.cutoff
          deeper := Tr.truncation.deeper
          terms := Tr.truncation.terms
          exact_terms := by
            intro x
            rw [Tr.truncation.exact_terms]
            rw [BA.child_children t.sign a t.band t.prefixValues hIn] }
        refine {
          truncation := trunc
          truncation_terms := fun c hc => Tr.truncation_terms c hc
          remainder := Tr.remainder
          local_remainder := ?_
          estimate := ?_ }
        · intro mem z hz
          obtain ⟨neigh, parent, childRep, rate, hopen, hzW, hWp, htagP, hch, hWr, htagR, heq⟩ :=
            Tr.local_remainder mem z ⟨hz.1, hz.2.1, readyTransCh a ha hz.2.2⟩
          let parent' := hrawP ▸ parent
          let hrawC (b : trunc.terms) :
              (BD.tail a).atlas.raw t.sign (PacketLabel.child t.band t.prefixValues b.val) =
                BA.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues b.val) :=
            (BA.child_raw t.sign a (PacketLabel.child t.band t.prefixValues b.val)
              (inChild_label_child hIn b.val)).symm
          let child' (b : trunc.terms) := hrawC b ▸ childRep b
          refine ⟨neigh, parent', child', rate, hopen, hzW, ?_, ?_, ?_, hWr, htagR, ?_⟩
          · rw [cast_raw_domain hrawP parent]
            exact hWp
          · rw [cast_raw_tag hrawP parent]
            exact htagP
          · intro b
            refine ⟨?_, ?_⟩
            · rw [cast_raw_domain (hrawC b) (childRep b)]
              exact (hch b).1
            · rw [cast_raw_tag (hrawC b) (childRep b), (hch b).2]
              let lab := PacketLabel.child t.band t.prefixValues b.val
              have hltL : i.val < lab.1.val := by
                have hval : lab.1.val = t.band.val + 1 := by simp [lab, PacketLabel.child]
                omega
              have hneL : lab.1.val ≠ i.val := ne_of_gt hltL
              obtain ⟨hltI, _, hcI⟩ := inChild_label_child hIn b.val
              have hcoord : lab.2 ⟨i.val, hltL⟩ = a := by
                have hidx : (⟨i.val, hltL⟩ : Fin lab.1.val) = ⟨i.val, hltI⟩ := Fin.ext rfl
                rw [hidx]
                exact hcI
              have hinL : InChild i π (lab.2 ⟨i.val, hltL⟩) lab := by
                rw [hcoord]
                simpa [lab] using inChild_label_child hIn b.val
              -- `a` is a let-binding, so the child key cannot be substituted.
              -- Transport the membership and apply the child lift at the projected key.
              exact
                (dep_app_eq
                    (fun x hx =>
                      ((childEval BA RE R hR x hx W hW (A.test mem) (E mem)).raw
                        t.sign lab).lift)
                    hcoord.symm ha).symm.trans
                  (bandEval_lift_child BA RE R hR W hW (E mem) t.sign lab hneL hltL
                    (hcoord.symm ▸ ha) hinL).symm
          · intro word
            have hfn :
                (fun x =>
                  (BA.atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent' x -
                    ∑ b : trunc.terms,
                      Complex.exp (-(b.val : ℂ) *
                        Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                        (BA.atlas.raw t.sign
                          (PacketLabel.child t.band t.prefixValues b.val)).value (child' b) x) =
                (fun x =>
                  ((BD.tail a).atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x -
                    ∑ b : Tr.truncation.terms,
                      Complex.exp (-(b.val : ℂ) *
                        Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                        ((BD.tail a).atlas.raw t.sign
                          (PacketLabel.child t.band t.prefixValues b.val)).value (childRep b) x) := by
              funext x
              apply congrArg₂ Sub.sub
              · exact congrFun (cast_raw_value hrawP parent) x
              · refine Finset.sum_congr rfl ?_
                intro b _
                apply congrArg₂ (· * ·)
                · rfl
                · exact congrFun (cast_raw_value (hrawC b) (childRep b)) x
            rw [hfn]
            exact heq word
        · intro mem word hw z hz
          have hwC : word ∈ (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a)
              (childReq i π a R)).derivatives := by simpa [tailRequested, childReq] using hw
          exact (Tr.estimate mem word hwC z ⟨hz.1, hz.2.1, readyTransCh a ha hz.2.2⟩).trans
            (mul_le_mul_of_nonneg_right (htransCh a ha) (Real.exp_pos _).le) }

private def bandBounds {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (bandDemand BA RE R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (K : ℝ)
    (hGrow : PacketLabelGrowth A E (bandDemand BA RE R hR) K)
    (hSide : bandSide BA RE R K ≤ R.minimumSideWeight) :
    TailBoundsOn (tailRequested i π R) BA.atlas A E B
      (fun a => bandEval BA RE R hR W hW (A.test a) (E a)) := by
  have hSideRe : RE.sideNeed R K ≤ R.minimumSideWeight :=
    le_trans (by unfold bandSide; exact le_realSup_base _ _) hSide
  have hSideCh (a : ℝ) (ha : a ∈ bandChildKeys i R) :
      (BD.tail a).sideNeed (childReq i π a R) K ≤ (childReq i π a R).minimumSideWeight :=
    le_trans (by
      unfold bandSide
      exact le_realSup_of_mem _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)) hSide
  have hGrowRe : PacketLabelGrowth A E (RE.demand R hR) K :=
    labelGrowth_of_refines
      (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR) (List.mem_cons_self))
      hGrow
  have hGrowCh (a : ℝ) (ha : a ∈ bandChildKeys i R) :
      PacketLabelGrowth A E (childDemand BD a R) K :=
    labelGrowth_of_refines
      (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))) hGrow
  let Bre := Classical.choice (RE.bounds R hR hG W
    (req_refines_trans
      (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR) (List.mem_cons_self))
      hW) ι A E B K hGrowRe hSideRe)
  let Bch : ∀ a (ha : a ∈ bandChildKeys i R),
      TailBoundsOn (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R))
        (BD.tail a).atlas A E B
        (fun t => childEval BA RE R hR a ha W hW (A.test t) (E t)) :=
    fun a ha => Classical.choice ((BD.tail a).bounds (childReq i π a R)
      (childReq_isPrefix i hi π a R) (childReq_guarded hG a) W
      (req_refines_trans
        (joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))) hW)
      ι A E B K (hGrowCh a ha) (hSideCh a ha))
  exact bandBoundsFromInputs BA RE R hR W hW ι A E B Bre Bch

/-- Forgetting demands of the test does not change the domains of the band tail's evaluation.
Source: 04-calculus.tex:93–109,101–127,356–390. -/
theorem bandEval_weaken {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (W W' : PacketRequest m n k b)
    (hW : (bandDemand BA RE R hR).Refines W) (hW' : (bandDemand BA RE R hR).Refines W')
    (h : W.Refines W') (hB : W.backstep = W'.backstep)
    (T : PacketTest F n b W') (E : PacketEvaluation C T) :
    (bandEval BA RE R hR W hW (T.weaken h) (E.weaken h)).domain =
      (bandEval BA RE R hR W' hW' T E).domain := by
  have hre :
      (reEval BA RE R hR W hW (T.weaken h) (E.weaken h)).domain =
        (reEval BA RE R hR W' hW' T E).domain := by
    unfold reEval
    exact RE.evaluate_weaken R hR W W' _ _ h hB T E
  have hchild (a : ℝ) (ha : a ∈ bandChildKeys i R) :
      (childEval BA RE R hR a ha W hW (T.weaken h) (E.weaken h)).domain =
        (childEval BA RE R hR a ha W' hW' T E).domain := by
    unfold childEval
    exact (BD.tail a).evaluate_weaken (childReq i π a R)
      (childReq_isPrefix i hi π a R) W W' _ _ h hB T E
  funext sign α
  unfold bandEval
  dsimp only
  split_ifs <;> try rfl
  · exact congrFun (congrFun hre sign) α
  · exact congrFun (congrFun (hchild _ _) sign) α

/- Proof sketch. `atlas := BA.atlas`; `root_eq := BA.root_eq`; `formula` from `BD.root_formula`, the
tails' formulas through `BA.child_raw`, and `.constant 0` on zero raws; `prefix_support` from
`BA.array` and the tails' `prefix_support` (prefix `Fin.snoc π a`).
Orders: every part keeps the request's jet and Taylor orders (`RE.demand_orders`,
`BD.tail_keeps` at the child requests, which keep `R`'s orders), so the join has `R`'s
orders: this gives `KeepsOrders` and makes the join stable under growth extensions.
Demand of `R`: split `R` into its band-`i` part (handled by `RE.demand R hR`), its
parts in the child regions `InChild i π a` for the finitely many `a` occurring
in its labels, uses and transitions (each a prefix tail request at
`⟨i + 1, Fin.snoc π a⟩`, answered by `(BD.tail a).demand`), and its remaining
labels (zero raws by `BA.other_raw`). `exists_request_join R` of these demands
gives the demand; it is a prefix tail request, contains the root labels, and is
guarded, and loose (every part is loose over a part of `R` with the controls of
`R`, so the join keeps them; `raiseSideWeight` and `GrowthExtension` pass through
the splitting). `growth` and `sideNeed`: maxima over the parts. Every part's demand
refines the join,
hence `W`. `evaluate`: glue `RE.evaluate` (on `bandPart i π R`, the band-`i` labels, uses and
transitions of the requested part, with the words of `R`) and the `(BD.tail a).evaluate`
along the same test label by label (child regions through `BA.child_raw`, a cast of
`LiftedEvaluation`; zero raws on `univ`). Bounds along `A`, `E`, `B` from
`RE.bounds` and the `(BD.tail a).bounds` on the same family: maximum of the finitely many constants, concatenated
thresholds (`threshold_base` from any part), minimum source precision, maximum join
reserve; losses, join losses, source pullbacks and growth,
safe columns and sources label by label; transitions at band `i` from `RE`, at
later bands in a child region from that tail (its truncation is a truncation of
`BA.atlas.tree` by `BA.child_children`, its representatives by `BA.child_raw`). -/
/-- The literal full tail constructed from a band atlas and its root estimates.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–390. -/
def bandTailCoreOf {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA) :
    PacketTailCore C D i π root :=
  {
    atlas := BA.atlas
    root_eq := BA.root_eq
    prefix_support := prefix_of_array BA
    formula := formula_of_band BD BA
    demand := bandDemand BA RE
    demand_refines := fun R hR =>
      joinReqs_refines_base (tailRequested i π R) (demandParts BA RE R hR)
    demand_guarded := bandDemand_guarded BA RE
    demand_loose := bandDemand_loose BA RE
    demand_raiseSideWeight := bandDemand_raise BA RE
    demand_transitions := bandDemand_transitions BA RE
    demand_growthExtension := fun L R hL hR h => bandDemand_ge BA RE hL hR h
    demand_mono := fun L R hL hR h => bandDemand_mono BA RE hL hR h
    demand_itemFits := bandDemand_itemFits BA RE
    demand_floor := bandDemand_floor BA RE
    evaluate := bandEval BA RE
    evaluate_weaken := bandEval_weaken BA RE
    demand_sameShape := fun _ _ hL hL' h => bandDemand_sameShape BA RE hL hL' h
    growth_sameShape := bandGrowth_sameShape BA RE
    growth := bandGrowth BA RE
    growth_raiseSideWeight := bandGrowth_raise BA RE
    growthOfBase := bandGrowthOfBase BA RE
    sideNeed := bandSide BA RE
    sideNeed_raiseSideWeight := bandSide_raise BA RE
    bounds := fun R hR hG W hW ι A E B K hGrow hSide =>
      ⟨bandBounds BA RE R hR hG W hW ι A E B K hGrow hSide⟩
  }

/-- The selected child request is a prefix-tail request.
Source: 03-separation.tex:91–112; 04-calculus.tex:101–127. -/
theorem bandChildRequest_prefix (i : Fin m) (hi : i.val + 1 < m) (π : Space i.val)
    (a : ℝ) (R : PacketRequest m n k b) :
    PrefixTailRequest ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R) :=
  childReq_isPrefix i hi π a R

/-- Child restriction retains guarded domain uses.
Source: 03-separation.tex:91–112; 04-calculus.tex:101–127. -/
theorem bandChildRequest_guarded {i : Fin m} {π : Space i.val}
    {R : PacketRequest m n k b} (hG : TailUsesGuarded R) (a : ℝ) :
    TailUsesGuarded (childReq i π a R) :=
  childReq_guarded hG a

/-- The joined band demand contains the actual root demand.
Source: 03-separation.tex:91–112; 04-calculus.tex:101–127. -/
theorem bandRootDemand_refines
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) :
    (RE.demand R hR).Refines (bandDemand BA RE R hR) :=
  joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR) List.mem_cons_self

/-- The joined demand contains each selected child's actual demand.
Source: 03-separation.tex:91–112; 04-calculus.tex:101–127. -/
theorem bandChildDemand_refines
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (a : ℝ) (ha : a ∈ bandChildKeys i R) :
    ((BD.tail a).demand (childReq i π a R)
      (bandChildRequest_prefix i hi π a R)).Refines (bandDemand BA RE R hR) :=
  joinReqs_refines_part (tailRequested i π R) (demandParts BA RE R hR)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))

/-- The full band's side requirement pays the root side requirement.
Source: 04-calculus.tex:101–127,356–390. -/
theorem bandRootSideNeed_le
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (K : ℝ) :
    RE.sideNeed R K ≤ (bandTailCoreOf BA RE).sideNeed R K := by
  change RE.sideNeed R K ≤ bandSide BA RE R K
  unfold bandSide
  exact le_realSup_base _ _

/-- The full band's side requirement pays every selected child requirement.
Source: 04-calculus.tex:101–127,356–390. -/
theorem bandChildSideNeed_le
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (K : ℝ) (a : ℝ) (ha : a ∈ bandChildKeys i R) :
    (BD.tail a).sideNeed (childReq i π a R) K ≤ (bandTailCoreOf BA RE).sideNeed R K := by
  change (BD.tail a).sideNeed (childReq i π a R) K ≤ bandSide BA RE R K
  unfold bandSide
  exact le_realSup_of_mem _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- The literal full band tail keeps the requested jet and Taylor orders.
Source: 04-calculus.tex:101–127,356–390. -/
theorem bandTailCoreOf_keepsOrders
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    : (bandTailCoreOf BA RE).KeepsOrders :=
  fun R hR => ⟨bandDemand_jet BA RE R hR, bandDemand_taylor BA RE R hR⟩

/-- Band data with a grafted atlas and its band estimates give a tail with that
atlas. Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–390. -/
theorem tailCore_of_band {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA) :
    ∃ T : PacketTailCore C D i π root, T.atlas = BA.atlas ∧ T.KeepsOrders := by
  exact ⟨bandTailCoreOf BA RE, rfl, fun R hR => ⟨bandDemand_jet BA RE R hR, bandDemand_taylor BA RE R hR⟩⟩

end Hilbert16.OwningSymbols
