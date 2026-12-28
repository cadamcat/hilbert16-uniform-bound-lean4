import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # The common chart after simultaneous ordinary moves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem moveOrdinaryInput {n l k : ℕ} {b : Space n} {c : Space l} (M : Move b c)
    (x : Space (l + k)) : packetOrdinaryInput (n := n) (k := k) (M.input k x) =
      M.ordinary (packetOrdinaryInput x) := by
  cases M with
  | affine b c L => exact funext (affinePacketInput_ordinary b c L x)
  | passive =>
    funext j
    simp [Move.input, Move.ordinary, packetOrdinaryInput, passiveInputProjection, passiveInputIndex,
      passiveOrdinaryProjection, coordinateSelector_apply]
  | «section» =>
    funext j
    simp [Move.input, Move.ordinary, Move.insert, packetOrdinaryInput]
    rfl

private theorem movedScale {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
    (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b) (ok : (M.calculate Y).isSome)
    (i : Fin (d + 1)) {x : Space (l + k)} (inside : x ∈ (M.slots Y ok i).core.realDomain) :
    (M.slots Y ok i).scale x = (Y i).scale (M.input k x) := by
  have real := (((M.calculate Y).get ok).property.2 i).2.2.1 x inside
  have scale : (M.slots Y ok i).scale x = (M.slots Y ok i).core.realScaleFunction x := by
    funext j
    unfold RealPacketField.scale
    rw [dif_pos inside, (M.slots Y ok i).core.realScale_identity x inside j]
  exact scale.trans real.2

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

private theorem move_instruction_no_store {n l : ℕ} {b : Space n} {c : Space l}
    (M : Move b c) (P : Prop) : (match M.instruction with
      | .absorb _ => P
      | _ => True) := by cases M <;> trivial

namespace Retention.PairedPaths

theorem map_of_mem {α β γ δ : Type*} {R : α → β → Prop} {Q : β → Prop}
    {xs : List α} {ys : List β} (h : PairedPaths R Q xs ys) (f : α → γ) (g : β → δ)
    {R' : γ → δ → Prop} {Q' : δ → Prop}
    (onPair : ∀ x ∈ xs, ∀ y ∈ ys, R x y → R' (f x) (g y))
    (onQuiet : ∀ y ∈ ys, Q y → Q' (g y)) : PairedPaths R' Q' (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | @pair x y xs ys rel rest ih =>
    exact .pair (onPair x List.mem_cons_self y List.mem_cons_self rel)
      (ih (fun a ha b hb r => onPair a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) r)
        (fun b hb q => onQuiet b (List.mem_cons_of_mem _ hb) q))
  | @quiet y xs ys rel rest ih =>
    exact .quiet (onQuiet y List.mem_cons_self rel)
      (ih (fun a ha b hb r => onPair a ha b (List.mem_cons_of_mem _ hb) r)
        (fun b hb q => onQuiet b (List.mem_cons_of_mem _ hb) q))

end Retention.PairedPaths

namespace Retention

variable {E D : Endpoint source} (p : Retention E D) {l l' : ℕ} {c : Space l} {c' : Space l'}
  {M : Move E.b c} {N : Move D.b c'} {old : (M.calculate E.slots).isSome}
  {new : (N.calculate D.slots).isSome}
  {oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point)}
  {newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point)}
  {ordinary : Fin l ↪ Fin l'} {base : ∀ i, c' (ordinary i) = c i}

local notation "E'" => E.afterMove M old oldSamples
local notation "D'" => D.afterMove N new newSamples
local notation "out" => p.moved M N old new oldSamples newSamples ordinary base

/-- Commuting moves with matched samples preserve the common real product room,
the actual scalar values and all retained signed arrays. Source: `04-calculus.tex:1121–1133`;
`05-elimination.tex:43–58,254–269,723–748`. -/
theorem sameStage_moved {sub : ℕ → ℕ} (same : p.SameStage sub)
    (hit : ∀ᶠ a in atTop, (out).project ((D').anchors.point a) = (E').anchors.point (sub a))
    (continuous : Tendsto N.ordinary (𝓝 c') (𝓝 D.b))
    (map : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x))
    (ordMap : ∀ x, coordinateSelector (𝕜 := ℝ) p.ordinary (N.ordinary x) =
      M.ordinary (coordinateSelector (𝕜 := ℝ) ordinary x)) : (out).SameStage sub := by
  obtain ⟨strict, _, clock, room, arrays⟩ := same
  refine ⟨strict, hit, clock, ?_, fun _ => p.moved_arrays M N old new oldSamples newSamples ordinary base
    (arrays _) continuous ordMap⟩
  obtain ⟨r, hr, room⟩ := room
  obtain ⟨s, hs, ball⟩ := Metric.mem_nhds_iff.mp (continuous.eventually (ball_mem_nhds D.b hr))
  refine ⟨s, hs, ?_⟩
  filter_upwards [room] with a common
  obtain ⟨ε, hε, roomAt⟩ := common
  refine ⟨ε, hε, fun x close free => ?_⟩
  let y := N.input D.k x
  have oldOrdinary : dist (D.field.ordinaryInput y) D.b < r := by
    exact lt_of_eq_of_lt (congrArg (fun v => dist v D.b) (moveOrdinaryInput (k := D.k) N x))
      (mem_ball.mp (ball (mem_ball.mpr close)))
  have oldFree : dist (D.field.freeInput y) (D.field.freeInput (D.anchors.point a)) < ε := by
    have sameInput : D.field.freeInput y = (D').field.freeInput x := funext (N.free x)
    have anchor : (D').field.freeInput ((D').anchors.point a) = D.field.freeInput (D.anchors.point a) := by
      funext j
      change newSamples.choose.point a (Fin.natAdd l' j) = D.anchors.point a (Fin.natAdd D.n j)
      rw [newSamples.choose_spec]
      exact N.free_sample D.anchors.point a j
    rw [sameInput, ← anchor]
    exact free
  obtain ⟨newInside, oldInside, sameInput, scales, values⟩ := roomAt y oldOrdinary oldFree
  have xInside : x ∈ (D').field.core.realDomain :=
    ((((N.calculate D.slots).get new).property.2 0).2.1 x).mpr newInside
  have projInside : (out).project x ∈ (E').field.core.realDomain :=
    ((((M.calculate E.slots).get old).property.2 0).2.1 ((out).project x)).mpr (map x ▸ oldInside)
  refine ⟨xInside, projInside, sameInput.trans (congrArg E.input (map x)), ?_, ?_⟩
  · intro j
    exact (congrFun (movedScale N D.slots new 0 xInside) _).trans ((scales j).trans
      ((congrArg (fun z => E.field.scale z j) (map x)).trans
        (congrFun (movedScale M E.slots old 0 projInside) j).symm))
  · intro i
    have here : x ∈ ((D').slots ((out).slot i)).core.realDomain :=
      ((D').history.slot_domain ((out).slot i)).symm ▸ xInside
    have there : (out).project x ∈ ((E').slots i).core.realDomain :=
      ((E').history.slot_domain i).symm ▸ projInside
    exact ((N.actual D.slots new (p.slot i) here).2.trans (values i)).trans
      ((congrArg (E.slots i).value (map x)).trans (M.actual E.slots old i there).2.symm)

/-- An exact hit of the original reference sequence transports the earlier chronological
germs through the two calculated moves. Their own positions are compared by the commuting
input maps. Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:43–58,254–269`. -/
theorem chronological_moved {sub : ℕ → ℕ} (before : p.chronological sub)
    (now : (out).SameStage sub) (kept : p.sameInsertion out) (step : p.step M.instruction N.instruction)
    (hit : ∀ a, N.input D.k ((D').anchors.point a) = D.anchors.point a)
    (map : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) : (out).chronological sub := by
  obtain ⟨skip, bound, selected, matched⟩ := before.2.2
  refine ⟨now, kept.2.2.1, skip, bound, fun hs => Position.append_preserves_leading_selection (selected hs), ?_⟩
  let f := M.input E.k
  let g := N.input D.k
  let oldStep := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ f, x.index ∘ id⟩ : Position source (l + E.k))
  let newStep := fun x : Position source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ g, x.index ∘ id⟩ : Position source (l' + D.k))
  change List.Forall₂ _ (E.path.map oldStep ++ [⟨E, M.instruction, f, id⟩])
    ((Position.append D D.path N.instruction g id).drop skip)
  rw [Position.drop_leading_selection_append bound selected]
  apply List.rel_append
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply List.Forall₂.imp _ matched
    intro I J h
    obtain ⟨pair, seq, stage, insert, action, clock, germs⟩ := h
    refine ⟨pair, seq, stage,
      ⟨insert.1, insert.2.1, insert.2.2.1, insert.2.2.2.trans kept.2.2.2.symm⟩, action, clock, ?_⟩
    filter_upwards [germs] with a oldGerm
    have convergence : Tendsto g (𝓝 ((D').anchors.point a)) (𝓝 (D.anchors.point a)) :=
      hit a ▸ (N.analytic ((D').anchors.point a)).continuousAt.tendsto
    filter_upwards [convergence.eventually oldGerm] with x agrees
    exact agrees.trans (congrArg I.input (map x))
  · apply List.Forall₂.cons _ (List.Forall₂.nil)
    exact ⟨p, sub, before.1, ⟨HEq.rfl, HEq.rfl, before.2.1, kept.2.2.2.symm⟩, step,
      Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => Eventually.of_forall map⟩

/-- A paired move transports an embedded recipe when its earlier maps
agree on the actual source neighborhoods of the moved reference. For a
literal section these neighborhoods are those of the selected section.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269`. -/
theorem general_moved_of_prefix_maps {sub : ℕ → ℕ} (before : p.Chronological sub)
    (now : (out).SameStage sub) (kept : p.sameInsertion out) (step : p.step M.instruction N.instruction)
    (map : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x))
    (prefixMaps : ∀ (I : Position source (E.n+E.k)), I ∈ E.path →
      ∀ (J : Position source (D.n+D.k)), J ∈ D.path →
      ∀ (pair : Retention I.before J.before) (seq : ℕ → ℕ),
        pair.SameStage seq → p.sameInsertion pair → pair.step I.instruction J.instruction →
        (∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
          pair.project (J.input x) = I.input (p.project x)) →
        ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 ((D').anchors.point a),
          pair.project (J.input (N.input D.k x)) = I.input (p.project (N.input D.k x))) :
    (out).Chronological sub := by
  have embedded : p.EmbeddedSteps sub := by
    rcases before.2.2 with plain | extended
    · exact (show p.chronological sub from ⟨before.1,before.2.1,plain⟩).embedded
    · exact extended
  refine ⟨now,kept.2.2.1,Or.inr ?_⟩
  let f := M.input E.k
  let g := N.input D.k
  let oldStep := fun x : Position source (E.n+E.k) =>
    (⟨x.before,x.instruction,x.input ∘ f,x.index ∘ id⟩ : Position source (l+E.k))
  let newStep := fun x : Position source (D.n+D.k) =>
    (⟨x.before,x.instruction,x.input ∘ g,x.index ∘ id⟩ : Position source (l'+D.k))
  unfold EmbeddedSteps
  change PairedPaths _ _ (E.path.map oldStep++[⟨E,M.instruction,f,id⟩])
    (D.path.map newStep++[⟨D,N.instruction,g,id⟩])
  apply PairedPaths.append
  · refine embedded.map_of_mem oldStep newStep ?_ ?_
    · intro I hi J hj receipt
      obtain ⟨pair,seq,stage,insert,action,slots,name,clock,germs⟩ := receipt
      refine ⟨pair,seq,stage,
        ⟨insert.1,insert.2.1,insert.2.2.1,insert.2.2.2.trans kept.2.2.2.symm⟩,
        action,slots,name,clock,?_⟩
      filter_upwards [prefixMaps I hi J hj pair seq stage insert action germs] with a agrees
      filter_upwards [agrees] with x atX
      exact atX.trans (congrArg I.input (map x))
    · intro _ _ quiet
      exact quiet
  · refine .pair ?_ .nil
    refine ⟨p,sub,before.1,⟨HEq.rfl,HEq.rfl,before.2.1,kept.2.2.2.symm⟩,step,?_,?_,
      Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => Eventually.of_forall map⟩
    · intro i
      exact ⟨i,rfl,rfl⟩
    · exact move_instruction_no_store M _

/-- The actual paired ordinary move continues an embedded recipe at
an exact hit of the earlier reference sequence. -/
theorem general_moved {sub : ℕ → ℕ} (before : p.Chronological sub)
    (now : (out).SameStage sub) (kept : p.sameInsertion out) (step : p.step M.instruction N.instruction)
    (hit : ∀ a, N.input D.k ((D').anchors.point a) = D.anchors.point a)
    (map : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) : (out).Chronological sub := by
  apply p.general_moved_of_prefix_maps before now kept step map
  intro I hi J hj pair seq stage insert action germs
  filter_upwards [germs] with a oldGerm
  have convergence : Tendsto (N.input D.k) (𝓝 ((D').anchors.point a)) (𝓝 (D.anchors.point a)) :=
    hit a ▸ (N.analytic ((D').anchors.point a)).continuousAt.tendsto
  exact convergence.eventually oldGerm

#print axioms Retention.general_moved_of_prefix_maps

#print axioms Retention.general_moved

end Retention

#print axioms Retention.sameStage_moved
#print axioms Retention.chronological_moved

end Hilbert16.CleanRoom
