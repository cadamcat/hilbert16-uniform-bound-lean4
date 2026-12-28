import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Calculus.SuffixMapAnalytic
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # The common chronology after projecting a physical point

The zero section need not hit the physical ambient anchor itself.
On the common ordinary room and at the same independent free input,
the previous analytic input-map comparison continues to the section.
Source: `04-calculus.tex:1121–1135`,
`05-elimination.tex:233–269,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {l l' : ℕ} {c : Space l} {c' : Space l'}
  {M : Move E.b c} {N : Move D.b c'} {old : (M.calculate E.slots).isSome}
  {new : (N.calculate D.slots).isSome}
  {oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point)}
  {newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point)}
  {ordinary : Fin l ↪ Fin l'} {base : ∀ i, c' (ordinary i) = c i}

local notation "E'" => E.afterMove M old oldSamples
local notation "D'" => D.afterMove N new newSamples
local notation "out" => p.moved M N old new oldSamples newSamples ordinary base

private theorem analytic_project {U V : Endpoint source} (g : Retention U V) (x : Space (V.n+V.k)) : AnalyticAt ℝ g.project x := by
  rw [g.project_eq]
  exact (coordinateSelector g.position).analyticAt x

private theorem relation_imp_of_positions {X Y : Type*} {p q : X → Y → Prop}
    {xs : List X} {ys : List Y} (pair : List.Forall₂ p xs ys)
    (step : ∀ x ∈ xs, ∀ y ∈ ys, p x y → q x y) : List.Forall₂ q xs ys := by
  induction pair with
  | nil => exact List.Forall₂.nil
  | @cons x y xs ys one rest ih =>
    exact List.Forall₂.cons (step x List.mem_cons_self y List.mem_cons_self one)
      (ih fun a ha b hb => step a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

set_option maxHeartbeats 4200000 in
/-- The matched chronology persists after a pair of ordinary moves
whose pulled-back anchors are in the same fixed-free ordinary room.
This includes projection to zero from a nearby nonzero transverse
coordinate. The old suffix germs are continued on convex product
balls before pulling back through the new moves. -/
theorem chronological_moved_near {sub : ℕ → ℕ} (before : p.chronological sub)
    (now : (out).SameStage sub) (kept : p.sameInsertion out) (step : p.step M.instruction N.instruction)
    (near : Tendsto (fun a => D.field.ordinaryInput (N.input D.k ((D').anchors.point a))) atTop (𝓝 D.b))
    (map : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) : (out).chronological sub := by
  have stage := before.1
  obtain ⟨skip,bound,selected,matched⟩ := before.2.2
  refine ⟨now,kept.2.2.1,skip,bound,fun hs => Position.append_preserves_leading_selection (selected hs),?_⟩
  let f := M.input E.k
  let g := N.input D.k
  let oldStep := fun x : Position source (E.n+E.k) =>
    (⟨x.before,x.instruction,x.input ∘ f,x.index ∘ id⟩ : Position source (l+E.k))
  let newStep := fun x : Position source (D.n+D.k) =>
    (⟨x.before,x.instruction,x.input ∘ g,x.index ∘ id⟩ : Position source (l'+D.k))
  change List.Forall₂ _ (E.path.map oldStep ++ [⟨E,M.instruction,f,id⟩])
    ((Position.append D D.path N.instruction g id).drop skip)
  rw [Position.drop_leading_selection_append bound selected]
  apply List.rel_append
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    have extend : ∀ (I : Position source (E.n+E.k)) (J : Position source (D.n+D.k)),
        I ∈ E.path → J ∈ D.path.drop skip →
        (∃ (q : Retention I.before J.before) (t : ℕ → ℕ), q.SameStage t ∧ p.sameInsertion q ∧
          q.step I.instruction J.instruction ∧
          (∀ᶠ a in atTop, t (J.index a) = I.index (sub a)) ∧
          ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a), q.project (J.input x) = I.input (p.project x)) →
        ∃ (q : Retention I.before J.before) (t : ℕ → ℕ), q.SameStage t ∧ (out).sameInsertion q ∧
          q.step I.instruction J.instruction ∧
          (∀ᶠ a in atTop, t (J.index a) = I.index (sub a)) ∧
          ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 ((D').anchors.point a), q.project (J.input (g x)) = I.input (f ((out).project x)) := by
      intro I J hI hJ receipt
      obtain ⟨q,t,qstage,insert,action,clock,germs⟩ := receipt
      refine ⟨q,t,qstage,⟨insert.1,insert.2.1,insert.2.2.1,insert.2.2.2.trans kept.2.2.2.symm⟩,action,clock,?_⟩
      obtain ⟨r,hr,room⟩ := stage.2.2.2.1
      have oldNear := D.anchors.ordinary_converges.eventually (ball_mem_nhds D.b hr)
      have newNear := near.eventually (ball_mem_nhds D.b hr)
      filter_upwards [room,oldNear,newNear,germs] with a shared uncorrected corrected aligned
      obtain ⟨ε,positive,common⟩ := shared
      let U := ball D.b r
      let V := ball (packetFreeInput (D.anchors.point a)) ε
      let W := productSet U V
      have openW : IsOpen W := productSet_open U V isOpen_ball isOpen_ball
      let L : Space (D.n+D.k) →L[ℝ] Space D.n := coordinateSelector (Fin.castAdd D.k)
      let K : Space (D.n+D.k) →L[ℝ] Space D.k := coordinateSelector (Fin.natAdd D.n)
      have convex : Convex ℝ W := by
        change Convex ℝ (L.toLinearMap ⁻¹' U ∩ K.toLinearMap ⁻¹' V)
        exact ((convex_ball _ _).linear_preimage L.toLinearMap).inter ((convex_ball _ _).linear_preimage K.toLinearMap)
      have original : D.anchors.point a ∈ W := ⟨uncorrected,mem_ball_self positive⟩
      have fixed : packetFreeInput (g ((D').anchors.point a)) = packetFreeInput (D.anchors.point a) := by
        funext j
        change N.input D.k ((D').anchors.point a) (Fin.natAdd D.n j) = D.anchors.point a (Fin.natAdd D.n j)
        calc
          _ = newSamples.choose.point a (Fin.natAdd l' j) := N.free (newSamples.choose.point a) j
          _ = _ := by rw [newSamples.choose_spec]; exact N.free_sample D.anchors.point a j
      have adjusted : g ((D').anchors.point a) ∈ W := by
        refine ⟨corrected,?_⟩
        change dist (packetFreeInput (g ((D').anchors.point a))) (packetFreeInput (D.anchors.point a)) < ε
        rw [fixed,dist_self]
        exact positive
      have admitted (x : Space (D.n+D.k)) (hx : x ∈ W) :
          x ∈ D.field.core.realDomain ∧ p.project x ∈ E.field.core.realDomain := ⟨(common x hx.1 hx.2).1,(common x hx.1 hx.2).2.1⟩
      have lhs : AnalyticOnNhd ℝ (q.project ∘ J.input) W := fun x hx =>
        (analytic_project q (J.input x)).comp (D.position_analytic (List.mem_of_mem_drop hJ) x (admitted x hx).1)
      have rhs : AnalyticOnNhd ℝ (I.input ∘ p.project) W := fun x hx =>
        (E.position_analytic hI (p.project x) (admitted x hx).2).comp (analytic_project p x)
      have agrees := lhs.eqOn_of_preconnected_of_eventuallyEq rhs convex.isPreconnected original aligned
      have pulled : ∀ᶠ x in 𝓝 ((D').anchors.point a), g x ∈ W :=
        (N.analytic ((D').anchors.point a)).continuousAt.tendsto.eventually (openW.mem_nhds adjusted)
      filter_upwards [pulled] with x hx
      exact (agrees hx).trans (congrArg I.input (map x))
    exact relation_imp_of_positions matched (fun I hi J hj h => extend I J hi hj h)
  · apply List.Forall₂.cons _ (List.Forall₂.nil)
    exact ⟨p,sub,stage,⟨HEq.rfl,HEq.rfl,before.2.1,kept.2.2.2.symm⟩,step,
      Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => Eventually.of_forall map⟩

#print axioms chronological_moved_near

end Hilbert16.CleanRoom.Retention
