import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
/-! # The room in the added free inputs through one step of a retest

`TubeKept` compares the free room of a later chart with the room `J` of the
primitive one along EVERY regime. A solve keeps it, a cut keeps it when the
new cut is the preimage of the old one, and a correction changes only the
centre, not the chart.
Source: `02-flags.tex:561–568`, `04-calculus.tex:675–687,1107–1137`, `05-elimination.tex:387–400,495–506`. -/
set_option autoImplicit false
noncomputable section
namespace Hilbert16.CleanRoom
open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
variable {T Tag Tag' : Type} {m₀ n₀ k₀ m n k l d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k} {b₀ : Space n₀}
  {b : Space n} {c : Space l} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Near the free inputs of every regime of `C`, each point of `J` whose retained inputs are admitted to the old chart
(`old`) lies in the free room of `C`. -/
def TubeKept (J : Set (Space k)) (old : Space k → Prop) (C : PacketCore Tag F n b) : Prop :=
  ∀ (B : PacketRegimeWitness C) (E : ℝ), ∀ᶠ a in atTop, ∀ v ∈ J,
    (∀ i, |v i - B.point a (Fin.natAdd n i)| ≤ E) → old v → v ∈ C.freeDomain

theorem TubeKept.start (C : PacketCore Tag F n b) (old : Space k → Prop) : TubeKept C.freeDomain old C :=
  fun _ _ => Eventually.of_forall fun _ _ hv _ _ => hv

/-- One step, from the comparison of the two free rooms along the regimes of the earlier chart. -/
theorem TubeKept.step {J : Set (Space k)} {old old' : Space k → Prop} {C : PacketCore Tag F n b} {D : PacketCore Tag' F l c}
    (h : TubeKept J old C) (shrink : ∀ v, old' v → old v)
    (lift : ∀ W : PacketRegimeWitness D, ∃ (s : ℕ → ℕ) (V : PacketRegimeWitness C), StrictMono s ∧
      ∀ a i, V.point a (Fin.natAdd n i) = W.point (s a) (Fin.natAdd l i))
    (keeps : ∀ (V : PacketRegimeWitness C) (E : ℝ), ∀ᶠ a in atTop, ∀ v ∈ C.freeDomain,
      (∀ i, |v i - V.point a (Fin.natAdd n i)| ≤ E) → old' v → v ∈ D.freeDomain) : TubeKept J old' D := by
  intro W E
  refine eventually_of_subseq fun φ hφ => ?_
  obtain ⟨s, V, _, free⟩ := lift (reindex W φ hφ)
  refine ⟨s, ?_⟩
  filter_upwards [h V E, keeps V E] with a h₁ h₂ v hv near ok
  have near' : ∀ i, |v i - V.point a (Fin.natAdd n i)| ≤ E := fun i => by rw [free a i]; exact near i
  exact h₂ v (h₁ v hv near' (shrink v ok)) near' ok

/-- SOLVE: any solution of the regular system, in particular the selected one. -/
theorem TubeKept.solve {q : ℕ} {u : Space q} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx} (S : Stage.Solution Y idx ready reg)
    {J : Set (Space k)} {old old' : Space k → Prop} (h : TubeKept J old (Y 0).core) (shrink : ∀ v, old' v → old v) :
    TubeKept J old' (S.scalar 0).core := by
  refine h.step shrink (fun W => ?_) fun V E => (S.free_near V E).mono fun a ha v hv near _ => ha v hv near
  have dom (a : ℕ) : W.point a ∈ S.1.problem.sourceDomain := S.source_of_scalar (W.admissible a)
  have center : u ∈ Metric.closedBall u S.1.problem.radius := Metric.mem_closedBall_self S.1.problem.radius_positive.le
  have lim : Tendsto (fun a j => realOrdinaryGraphInput (W.point a) u (Fin.castAdd k j)) atTop (𝓝 (Fin.append b u)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [realOrdinaryGraphInput, packetOrdinaryInput] using tendsto_pi_nhds.mp W.ordinary_converges j
    · simp [realOrdinaryGraphInput]
  obtain ⟨s, hs, V, hV⟩ := regimeAt_of_free W (Y 0).core (fun a => realOrdinaryGraphInput (W.point a) u)
    (fun a => S.1.context_room _ (dom a) u center) lim (fun a j => by simp [realOrdinaryGraphInput, packetFreeInput])
  exact ⟨s, V, hs, fun a i => by rw [hV]; simp [realOrdinaryGraphInput, packetFreeInput]⟩

/-- CUT: the new free room is the present one intersected with the preimage of the old cut. -/
theorem TubeKept.cut {C : PacketCore Tag F n b} {U : Set (Space n)} {W : Set (Space k)} (inside : Inside C U W)
    {J : Set (Space k)} {old old' : Space k → Prop} (h : TubeKept J old C) (shrink : ∀ v, old' v → old v)
    (preimage : ∀ v ∈ C.freeDomain, old' v → v ∈ W) : TubeKept J old' (recut C U W inside) := by
  refine h.step shrink (fun B => ?_) fun _ _ => Eventually.of_forall fun _ v hv _ ok => preimage v hv ok
  obtain ⟨s, hs, V, hV⟩ := regimeAt_of_free B C B.point (fun a => inside.2.2.2 (B.admissible a)) B.ordinary_converges
    (fun _ _ => rfl)
  exact ⟨s, V, hs, fun a i => by rw [hV]; rfl⟩

/-- THE POWER BALL AT ANY CENTRE. `B` is the regime of the later chart AFTER the step, so it may be a corrected one.
The premise is the room of the primitive chart at that same centre. -/
theorem TubeKept.power_room {J : Set (Space k)} {old : Space k → Prop} {C : PacketCore Tag F n b} (h : TubeKept J old C)
    (free : Fin k₀ ↪o Fin k) (B : PacketRegimeWitness C) {r : ℕ → ℝ} (limit : Tendsto r atTop (𝓝 0)) (pos : ∀ a, 0 < r a)
    {e : ℝ} {pw : ℕ} (hpw : 1 ≤ pw)
    (admitted : ∀ a (v : Space k), (∀ i, v (free i) = B.point a (Fin.natAdd n (free i))) → old v)
    (room : ∀ᶠ a in atTop, ∀ v : Space k, (∀ i, v (free i) = B.point a (Fin.natAdd n (free i))) →
      (∀ i, i ∉ range free → |v i - B.point a (Fin.natAdd n i)| < e * r a ^ pw) → v ∈ J) :
    ∀ᶠ a in atTop, ∀ v : Space k, (∀ i, v (free i) = B.point a (Fin.natAdd n (free i))) →
      (∀ i, i ∉ range free → |v i - B.point a (Fin.natAdd n i)| < e * r a ^ pw) → v ∈ C.freeDomain := by
  have small : Tendsto (fun a => e * r a ^ pw) atTop (𝓝 0) := by
    have t := (limit.pow pw).const_mul e
    rwa [zero_pow (by omega), mul_zero] at t
  filter_upwards [h B 1, room, small.eventually (gt_mem_nhds one_pos)] with a tube inJ tiny v same near
  refine tube v (inJ v same near) (fun i => ?_) (admitted a v same)
  by_cases hi : i ∈ range free
  · obtain ⟨j, rfl⟩ := hi
    rw [same j, sub_self, abs_zero]
    exact zero_le_one
  · exact ((near i hi).trans tiny).le

/-! ## The three one-step histories -/
variable {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- One correction. The chart is the same and the centre is the corrected regime, whichever free inputs the offset moves. -/
theorem room_after_adjust (offset : ℕ → Space (n + k)) (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a))
    (free : Fin k₀ ↪o Fin k) {J : Set (Space k)} {old : Space k → Prop} (h : TubeKept J old (Y 0).core)
    {r : ℕ → ℝ} (limit : Tendsto r atTop (𝓝 0)) (pos : ∀ a, 0 < r a) {e : ℝ} {pw : ℕ} (hpw : 1 ≤ pw)
    (admitted : ∀ a (v : Space k), (∀ i, v (free i) = (B.point a + offset a) (Fin.natAdd n (free i))) → old v)
    (room : ∀ᶠ a in atTop, ∀ v : Space k, (∀ i, v (free i) = (B.point a + offset a) (Fin.natAdd n (free i))) →
      (∀ i, i ∉ range free → |v i - (B.point a + offset a) (Fin.natAdd n i)| < e * r a ^ pw) → v ∈ J) :
    ∀ᶠ a in atTop, ∀ v : Space k, (∀ i, v (free i) = (B.point a + offset a) (Fin.natAdd n (free i))) →
      (∀ i, i ∉ range free → |v i - (B.point a + offset a) (Fin.natAdd n i)| < e * r a ^ pw) →
        v ∈ (Y 0).core.freeDomain := by
  obtain ⟨V, hV⟩ := ok
  have key := h.power_room free V limit pos (e := e) hpw
  rw [hV] at key
  exact key admitted room

/-- One cut, with the slots of the history. -/
theorem tube_after_narrow (U : Set (Space n)) (W : Set (Space k)) (cut : Stage.cuttable Y U W) {J : Set (Space k)}
    {old old' : Space k → Prop} (h : TubeKept J old (Y 0).core) (shrink : ∀ v, old' v → old v)
    (preimage : ∀ v ∈ (Y 0).core.freeDomain, old' v → v ∈ W) : TubeKept J old' (Stage.cut Y U W cut 0).core :=
  h.cut (cut.choose 0) shrink preimage
end Hilbert16.CleanRoom
#print axioms Hilbert16.CleanRoom.TubeKept.step
#print axioms Hilbert16.CleanRoom.TubeKept.solve
#print axioms Hilbert16.CleanRoom.TubeKept.cut
#print axioms Hilbert16.CleanRoom.TubeKept.power_room
#print axioms Hilbert16.CleanRoom.room_after_adjust
#print axioms Hilbert16.CleanRoom.tube_after_narrow
