import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveChildren
import Hilbert16.CleanRoom.Calculus.PositiveFringeCost
import Hilbert16.CleanRoom.Calculus.PositiveInsideGap
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWeight
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The deleted children from their normalized jets

The weight step of the deleted children is done for each configuration. When along a sequence of configurations and
points the deleted children have normalized jets, at most `exp (-(budget + 2 - a) Re Z_j)` along the subwords of the
word, the weighted children are at most the weight factor of the configuration times `exp (-(budget + 1) Re Z_j)`; the
level of the configuration makes `Re Z_j` exceed the logarithm of the factor, so the deleted children are bounded with
the constant `1`. The normalized jets along sequences are the named premise `NegativeChildSequences`; they come from
the chain on a certified family through the points, the words and the germs.
Source: `03-separation.tex:1335–1354`; `04-calculus.tex:301–309,494–558`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

namespace CoreConfiguration

variable {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- The real part of the band scale of the transition of a point, on the response. -/
def scaleAt (c : CoreConfiguration D continuation room words) (p : c.Point) : ℝ :=
  (((c.O.family.test p.i).geometry.determination p.t.sign p.t.band).scale p.t.band p.z).re

/-- The angle of the band of the transition of a point, on the response. -/
def epsAt (c : CoreConfiguration D continuation room words) (p : c.Point) : ℝ :=
  (c.O.family.test p.i).geometry.epsilon p.t.band

/-- The join cost of the band of the transition of a point, on the path of the response. -/
def joinAt (c : CoreConfiguration D continuation room words) (p : c.Point) : ℝ :=
  (c.O.family.test p.i).path.joinCost p.t.band p.z.re

/-- For each configuration there is a level from which, at its points ready at that level, the real part of the band
scale is at most twice the angle times the join cost. Source: `02-flags.tex:581–634`; `04-calculus.tex:528–533`. -/
theorem exists_level_scale (c : CoreConfiguration D continuation room words) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ p : c.Point,
      ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) p.i p.z →
        c.scaleAt p ≤ 2 * c.epsAt p * c.joinAt p := by
  obtain ⟨G, cG, readyG⟩ := c.atTargets
  obtain ⟨H₀, c₀, _, window⟩ := exists_response_window c.O cG readyG
  obtain ⟨Hs, cs, scale⟩ := exists_far_fringe_scale_re_le c.O.family
  obtain ⟨q₁, hq₁⟩ := exists_level_ready (F := F) (H := H₀) c₀
  obtain ⟨q₂, hq₂⟩ := exists_level_ready (F := F) (H := Hs) cs
  refine ⟨⌈max q₁ q₂⌉₊, fun q hq p target => ?_⟩
  have hqr : max q₁ q₂ ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq)
  have fwd : ForwardTarget c.A H₀ p.i p.z :=
    ⟨target.1, target.2.1, hq₁ q (le_of_max_le_left hqr) _ _ target.2.2⟩
  exact scale p.i p.t.sign p.t.band p.z p.hz (window p.i p.z fwd)
    ((c.O.ready_iff p.i Hs p.z.re).mpr (hq₂ q (le_of_max_le_right hqr) _ _ target.2.2))

#print axioms exists_level_scale

/-- The deleted children at a point have normalized jets: along every subword of the word of the point, the jet of the
deleted child `a` is at most `exp (-(budget + 2 - a) Re Z_j)`. -/
def ChildrenNormalized (c : CoreConfiguration D continuation room words) (p : c.Point) : Prop :=
  ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms, a < 0 →
    ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist p.word →
      ‖((c.O.evaluation p.i).raw p.t.sign (PacketLabel.child p.t.band p.t.prefixValues a)).jet u p.z‖ ≤
        Real.exp (-(p.t.budget + 2 - a) * c.scaleAt p)

/-- For each configuration there is a level from which, at its points ready at that level, normalized deleted children
give the bound of the deleted children with the constant `1`. Source: `04-calculus.tex:301–309,513–534`. -/
theorem exists_level_bound (c : CoreConfiguration D continuation room words) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ p : c.Point,
      ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) p.i p.z → c.ChildrenNormalized p →
        c.Bound 1 p := by
  classical
  obtain ⟨B, H, _, cH, bound⟩ := normalizedChild_bound c.O c.atTargets (asked := c.request')
    (fun w hw => c.working.2.2.1 hw) one_pos
  let W : ℝ := ((D.plan c.Q).working.transitions.attach.map fun t =>
    ∑ word ∈ c.request'.derivatives, ∑ a ∈ ((D.plan c.Q).truncation t.1 t.2).terms.filter (· < 0),
      childWeightFactor F t.1.band word a B).foldr max 0
  obtain ⟨q₁, hq₁⟩ := exists_level_ready (F := F) (H := H) cH
  obtain ⟨q₂, hq₂⟩ := exists_level_scale_ge (m := m) (n := n) (k := k) (F := F) (b := b)
    c.O.family.bufferBound (Real.log (max 1 W))
  refine ⟨⌈max q₁ q₂⌉₊, fun q hq p target normalized => ?_⟩
  have hqr : max q₁ q₂ ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq)
  have fwd : ForwardTarget c.A H p.i p.z :=
    ⟨target.1, target.2.1, hq₁ q (le_of_max_le_left hqr) _ _ target.2.2⟩
  have hS : Real.log (max 1 W) ≤ c.scaleAt p :=
    hq₂ q (le_of_max_le_right hqr) (c.O.family.test p.i) (c.O.family.buffer_bound p.i) p.t.sign p.t.band p.z
      p.hz.1 ((c.O.ready_iff p.i _ p.z.re).mpr target.2.2)
  set S := c.scaleAt p with hSdef
  have each : ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms.filter (· < 0),
      ‖transitionChildJet (c.O.evaluation p.i) p.t a p.word p.z‖ ≤
        childWeightFactor F p.t.band p.word a B * Real.exp (-(p.t.budget + 1) * S) := by
    intro a ha
    obtain ⟨hmem, hneg⟩ := Finset.mem_filter.mp ha
    have h := bound p.i p.t a (p.t.budget + 2 - a) p.word p.hword p.z p.hz fwd (normalized a hmem hneg)
    refine le_of_le_of_eq h ?_
    congr 2
    simp only [hSdef, CoreConfiguration.scaleAt]
    ring
  have hsum : ∑ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms.filter (· < 0),
      childWeightFactor F p.t.band p.word a B ≤ W := by
    have h1 : ∑ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms.filter (· < 0),
        childWeightFactor F p.t.band p.word a B ≤
        ∑ word ∈ c.request'.derivatives, ∑ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms.filter (· < 0),
          childWeightFactor F p.t.band word a B :=
      Finset.single_le_sum (f := fun word => ∑ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms.filter (· < 0),
          childWeightFactor F p.t.band word a B)
        (fun word _ => Finset.sum_nonneg fun a _ => childWeightFactor_nonneg _ _ _ _ _) p.hword
    exact h1.trans (le_foldr_max _ _ (List.mem_map.mpr ⟨⟨p.t, p.ht⟩, List.mem_attach _ _, rfl⟩))
  have hW : max 1 W ≤ Real.exp S := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left 1 W))]
    exact Real.exp_le_exp.mpr hS
  unfold Bound
  calc ∑ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms.filter (· < 0),
        ‖transitionChildJet (c.O.evaluation p.i) p.t a p.word p.z‖
      ≤ ∑ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms.filter (· < 0),
        childWeightFactor F p.t.band p.word a B * Real.exp (-(p.t.budget + 1) * S) := Finset.sum_le_sum each
    _ = (∑ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms.filter (· < 0),
        childWeightFactor F p.t.band p.word a B) * Real.exp (-(p.t.budget + 1) * S) := by rw [Finset.sum_mul]
    _ ≤ max 1 W * Real.exp (-(p.t.budget + 1) * S) :=
        mul_le_mul_of_nonneg_right (hsum.trans (le_max_right _ _)) (Real.exp_pos _).le
    _ ≤ Real.exp S * Real.exp (-(p.t.budget + 1) * S) := mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le
    _ = 1 * Real.exp (-p.t.budget * S) := by
        rw [← Real.exp_add, one_mul]
        congr 1
        ring

#print axioms exists_level_bound

end CoreConfiguration

/-- The named premise of the deleted children: along every sequence of configurations with angles below `1 / (q + 1)`
and of their points ready at the levels `q`, the deleted children eventually have normalized jets. It is paid by the
chain on a certified family through the points, the induction on the words and the germs.
Source: `03-separation.tex:1211–1287,1335–1354`; `04-calculus.tex:494–534`. -/
def NegativeChildSequences (D : PacketData C) (continuation : RoomComplexPathSupply C D) (room : Set (ComplexSpace n))
    (words : PacketRequest m n k b) : Prop :=
  ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point),
    (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
    (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q)) →
    ∀ᶠ q in atTop, (c q).ChildrenNormalized (p q)

/-- The sequence statement of the deleted children from normalized deleted children along sequences: the level of a
configuration is the larger of `q` and its own level of the weight step. Source: `04-calculus.tex:494–558`. -/
theorem negativeSequences_of_children {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
    (children : NegativeChildSequences D continuation room words) :
    NegativeSequences D continuation room words := by
  classical
  choose q₀ hq₀ using fun c : CoreConfiguration D continuation room words => c.exists_level_bound
  choose q₁ hq₁ using fun c : CoreConfiguration D continuation room words => c.exists_level_scale
  refine ⟨fun c q => max q (max (q₀ c) (q₁ c)), fun c p angles targets => ⟨1, ?_⟩⟩
  have targets' : ∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i
      (p q).z := fun q =>
    ⟨(targets q).1, (targets q).2.1,
      rateGapLevelThreshold_ready_mono (by exact_mod_cast le_max_left q (max (q₀ (c q)) (q₁ (c q)))) (targets q).2.2⟩
  have scale : ∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q) := fun q =>
    hq₁ (c q) _ ((le_max_right _ _).trans (le_max_right _ _)) (p q) (targets q)
  filter_upwards [children c p angles targets' scale] with q normalized
  exact hq₀ (c q) _ ((le_max_left _ _).trans (le_max_right _ _)) (p q) (targets q) normalized

#print axioms negativeSequences_of_children

end Hilbert16.CleanRoom
