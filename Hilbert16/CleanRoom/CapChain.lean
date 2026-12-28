import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.CapSingle
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
/-! # A common threshold for the finite chain of capped gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cap

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}

variable {X : ExplicitFlagPaths A B} {c : Fin k} {i j l : Fin m}

theorem estimate.trans (left : estimate (c := c) X i j) (right : estimate (c := c) X j l) :
    estimate (c := c) X i l := by
  intro ε pos
  filter_upwards [left _ (half_pos pos),right _ (half_pos pos)] with u h g
  intro q start
  obtain ⟨hl,dl⟩ := h q start
  obtain ⟨hr,dr⟩ := g q start
  exact ⟨by linarith only [hl,hr],by linarith only [dl,dr]⟩

/-- All gaps between the first free successor and the leading
child have that same cap owner. The two inequalities telescope
at a single threshold for the entire family.
Source: `02-flags.tex:305–322,470–487`. -/
theorem chain (sat : Saturated A) {d e : Fin m} (next : e.val = d.val + 1)
    (free : e ∈ Set.range F.freeNode) (lead : LeadingChild F d (F.freeNode c))
    (lower : ∀ q u, Real.exp u ≤ (X.path q).referenceLog (F.freeNode c) u)
    (rate : ∀ q u, 0 ≤ u → 1 ≤ (X.path q).rate (F.freeNode c) u) :
    ∀ i, d < i → i ≤ F.freeNode c → estimate (c := c) X i (F.freeNode c) := by
  refine down_induction fun i ih hi hle => ?_
  rcases hle.eq_or_lt with rfl | lt
  · intro ε pos
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    intro q _
    have nonneg := zero_le_one.trans (rate q u hu)
    rw [sub_self,sub_self]
    exact ⟨by positivity,by positivity⟩
  obtain ⟨l,rfl⟩ := free_of_between_leading sat lead.1 next free lead hi lt.le
  have room : (F.freeNode l).val + 1 < m := lt_of_le_of_lt (Fin.lt_def.mp lt) (F.freeNode c).isLt
  have atMost := succNode_le_of_lt room lt
  have above := hi.trans (succNode_lt _ room)
  obtain ⟨n,hn⟩ := free_of_between_leading sat lead.1 next free lead above atMost
  have adjacent : (F.freeNode n).val = (F.freeNode l).val + 1 := by rw [hn]; rfl
  have cap := capOwner_of_between sat lead.1 next free lead hi lt
  have step := single adjacent cap lower rate
  rw [hn] at step
  exact step.trans (ih _ (succNode_lt _ room) above atMost)

#print axioms estimate.trans
#print axioms chain

end Hilbert16.CleanRoom.Cap
