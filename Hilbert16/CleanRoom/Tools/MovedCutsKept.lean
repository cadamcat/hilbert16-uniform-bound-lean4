import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.MovedAnchorsAdmitted
import Hilbert16.CleanRoom.Tools.PlanRealization
/-! # Cuts which keep the moved anchors

A record which holds eventually along every regime of a chart holds eventually
at points of its room near a regime whose ordinary inputs approach the base:
such points lie, along a subsequence, on a regime. So a quiet cut keeps the
moved anchors of the chart before it, which its first chart admits by the unit
slice about its anchors, and a paired cut keeps those whose retained free inputs
lie in the old cut and in the room before it.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:110–115,139–143,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

/-- A property which holds eventually along every regime holds eventually at
points of the room whose ordinary inputs approach the base and whose free inputs
stay within a fixed distance of a regime. -/
theorem eventually_near_regimes (E : Endpoint source) {Q : Space (E.n+E.k) → Prop}
    (rec : ∀ V : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop, Q (V.point a))
    {z : ℕ → Space (E.n+E.k)} (inside : ∀ᶠ a in atTop, z a ∈ E.field.core.realDomain)
    (ord : Tendsto (fun a => E.field.ordinaryInput (z a)) atTop (𝓝 E.b))
    (W : PacketRegimeWitness E.field.core) {M : ℝ}
    (near : ∀ᶠ a in atTop, ∀ i, |z a (Fin.natAdd E.n i) - W.point a (Fin.natAdd E.n i)| ≤ M) :
    ∀ᶠ a in atTop, Q (z a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (inside.and near)
  apply eventually_of_subseq
  intro φ hφ
  have hψ : StrictMono (fun a => φ (a + N)) := fun x y h => hφ (Nat.add_lt_add_right h _)
  have ge : ∀ a, N ≤ φ (a + N) := fun a => (Nat.le_add_left N a).trans (hφ.id_le _)
  let x : ℕ → Space (E.n+E.k) := fun a => z (φ (a + N))
  obtain ⟨s, _, V, hV⟩ := regimeAt_of_free_near (reindex W _ hψ) E.field.core x
    (fun a => (hN _ (ge a)).1) (ord.comp hψ.tendsto_atTop) (fun a i => (hN _ (ge a)).2 i)
  refine ⟨fun a => s a + N, ?_⟩
  filter_upwards [rec V] with a ha
  rw [hV] at ha
  exact ha

/-- Moved anchors stay within one of the anchors on the free inputs. -/
theorem moved_near (U : Endpoint source) {c : ℕ → ℕ} (hc : StrictMono c)
    {ζ : ℕ → Space (U.n + U.k)} (small : Tendsto ζ atTop (𝓝 0)) :
    ∀ᶠ a in atTop, ∀ i, |(U.anchors.point (c a) + ζ a) (Fin.natAdd U.n i) -
      (reindex U.anchors c hc).point a (Fin.natAdd U.n i)| ≤ 1 := by
  filter_upwards [free_small small] with a h i
  change |(U.anchors.point (c a) + ζ a) (Fin.natAdd U.n i) - U.anchors.point (c a) (Fin.natAdd U.n i)| ≤ 1
  rw [Pi.add_apply, add_sub_cancel_left]
  exact (h i).le.trans (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- A quiet cut keeps the moved anchors of the chart before it which lie in its
room: their free inputs retained by the recorded first chart lie in the unit
slice about its anchors, so in its room, and the record holds along a regime
through them. -/
theorem quietCut_keeps {N : ℕ} {y : Position source N} (record : QuietCut y)
    {Uc : Set (Space y.before.n)} {Wc : Set (Space y.before.k)} (hy : y.instruction = .narrow Uc Wc)
    (ret : (ℕ → ℝ) → Prop) : y.before.CutKeeps Wc ret := by
  intro c hc ζ hζ fixedζ _ adm
  obtain ⟨M, g, t, ht, close, orig, recd⟩ := record Uc Wc hy
  have slice := M.firstSlice
  unfold Endpoint.FirstSlice at slice
  have moved : Tendsto (fun a => M.first.field.freeInput (g.project (y.before.anchors.point (c a) + ζ a)) -
      M.first.field.freeInput (M.first.anchors.point (t (c a)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun a => fun l => ζ a (Fin.natAdd y.before.n (g.free l))) atTop (𝓝 0) :=
      tendsto_pi_nhds.2 fun l => by
        simpa using (tendsto_pi_nhds.1 hζ) (Fin.natAdd y.before.n (g.free l))
    have sum := (close.comp hc.tendsto_atTop).add h2
    rw [add_zero] at sum
    refine sum.congr fun a => ?_
    funext l
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Retention.freeInput_project,
      RealPacketField.freeInput]
    ring
  have admitted : ∀ᶠ a in atTop, g.FreeAdmitted (y.before.anchors.point (c a) + ζ a) := by
    filter_upwards [moved.eventually (ball_mem_nhds 0 one_pos),
      (ht.comp hc).tendsto_atTop.eventually slice, hc.tendsto_atTop.eventually orig] with a hm hs ho
    unfold Retention.FreeAdmitted
    refine hs _ ?_ (fun i => ?_)
    · show dist (M.first.field.freeInput (g.project (y.before.anchors.point (c a) + ζ a)))
        (M.first.field.freeInput (M.first.anchors.point (t (c a)))) < 1
      rw [dist_eq_norm]
      simpa [mem_ball, dist_zero_right] using hm
    · have e1 : ∀ z : Space (y.before.n + y.before.k),
          M.first.field.freeInput (g.project z) (M.first.oldFree i) =
            y.before.field.freeInput z (y.before.oldFree i) := by
        intro z
        rw [Retention.freeInput_project]
        dsimp only
        rw [g.oldFree]
      rw [e1, Function.comp_apply, ← ho i, e1]
      simp only [RealPacketField.freeInput, Pi.add_apply]
      rw [fixedζ a i, add_zero]
  have kept := y.before.eventually_near_regimes
    (Q := fun z => g.FreeAdmitted z → y.before.field.freeInput z ∈ Wc) recd adm
    (y.before.moved_ordinary_tendsto hc hζ) (reindex y.before.anchors c hc) (y.before.moved_near hc hζ)
  filter_upwards [kept, admitted] with a h1 h2
  exact h1 h2

set_option backward.isDefEq.respectTransparency false in
/-- A paired cut keeps the moved anchors of the chart before it which lie in its
room and whose retained free inputs lie in the room before the old cut and in the
old cut. -/
theorem cutTube_keeps {E D : Endpoint source} {g : Retention E D}
    {Ux : Set (Space E.n)} {Wx : Set (Space E.k)} {Uy : Set (Space D.n)} {Wy : Set (Space D.k)}
    (cut : g.CutTube (.narrow Ux Wx) (.narrow Uy Wy)) (ret : (ℕ → ℝ) → Prop)
    (reads : ∀ z : Space (D.n+D.k), ret (readFree z) →
      E.field.freeInput (g.project z) ∈ E.field.core.freeDomain ∧ E.field.freeInput (g.project z) ∈ Wx) :
    D.CutKeeps Wy ret := by
  intro c hc ζ hζ _ r adm
  have regimes : ∀ V : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop,
      (fun z => ret (readFree z) → D.field.freeInput z ∈ Wy) (V.point a) := by
    intro V
    filter_upwards [cut Ux Wx Uy Wy rfl rfl V] with a ha hr
    exact ha (reads _ hr).1 (reads _ hr).2
  have kept := D.eventually_near_regimes
    (Q := fun z => ret (readFree z) → D.field.freeInput z ∈ Wy) regimes adm (D.moved_ordinary_tendsto hc hζ)
    (reindex D.anchors c hc) (D.moved_near hc hζ)
  filter_upwards [kept, r] with a h1 h2
  exact h1 h2

end Endpoint

#print axioms Endpoint.eventually_near_regimes
#print axioms Endpoint.quietCut_keeps
#print axioms Endpoint.cutTube_keeps

end Hilbert16.CleanRoom
