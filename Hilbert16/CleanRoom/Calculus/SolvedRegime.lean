import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.LabelSlotChart
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedSlotCore
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetNormalization
/-! # Regimes of the solved slots along the erased anchors of the context

A regime of a chart has its own free inputs as free scales. Erasing the unknowns keeps the free inputs and sends the
ordinary inputs to the ordinary point. So the anchors of a regime, with the unknowns erased, carry a regime of every
core on the smaller chart whose room they enter on a tail; the dependent scales are reevaluated with the new bounded
backgrounds along a subsequence. The erased anchors of the context enter the room of the graph on a tail, since a
saturated sequence enters every far region. Hence every solved slot has a regime along the erased anchors.
Source: `02-flags.tex:51–71,192–259,467–493`; `04-calculus.tex:210–241,675–687,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

section Erased

variable {T₁ T₂ : Type} {m k n q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore T₁ F (n + q) (Fin.append b u)}

/-- With the unknowns erased, the ordinary inputs of the anchors of a regime tend to the ordinary point. -/
theorem erased_ordinary_tendsto (A : PacketRegimeWitness C) :
    Tendsto (fun a => packetOrdinaryInput (eraseGraphState (A.point a))) atTop (𝓝 b) := by
  have proj : Continuous fun v : Space (n + q) => fun i : Fin n => v (Fin.castAdd q i) :=
    continuous_pi fun i => continuous_apply _
  have h := (proj.tendsto (Fin.append b u)).comp A.ordinary_converges
  simp only [Function.comp_def, Fin.append_left] at h
  refine h.congr fun a => ?_
  funext i
  simp only [packetOrdinaryInput, eraseGraphState, Fin.append_left]

/-- With the unknowns erased, the free inputs of the anchors of a regime are its free scales. -/
theorem erased_free (A : PacketRegimeWitness C) (a : ℕ) :
    packetFreeInput (eraseGraphState (A.point a)) = fun l => A.flag.scale a (F.freeNode l) := by
  funext l
  rw [A.flag_scale, ← C.realScale_identity _ (A.admissible a), Target.independent C _ (A.admissible a)]
  simp only [packetFreeInput, eraseGraphState, Fin.append_right]

/-- With the unknowns erased, the free inputs of the anchors of a regime lie in the free room of its chart. -/
theorem erased_free_room (A : PacketRegimeWitness C) (a : ℕ) :
    packetFreeInput (eraseGraphState (A.point a)) ∈ C.freeDomain := by
  have h := ((C.real_domain_product _).mp (A.admissible a)).2
  have e : packetFreeInput (eraseGraphState (A.point a)) = fun j => A.point a (Fin.natAdd (n + q) j) := by
    funext l
    simp only [packetFreeInput, eraseGraphState, Fin.append_right]
  rw [e]
  exact h

/-- The anchors of a regime with the unknowns erased carry a regime of a core on the smaller chart along a
subsequence, as soon as they enter its room on a tail. Source: `02-flags.tex:192–259`; `04-calculus.tex:1107–1137`. -/
theorem regimeAt_erased (A : PacketRegimeWitness C) (D : PacketCore T₂ F n b)
    (inside : ∀ᶠ a in atTop, eraseGraphState (A.point a) ∈ D.realDomain) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt D (fun a => eraseGraphState (A.point (s a))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp inside
  have shift : StrictMono fun a : ℕ => a + N := fun _ _ h => Nat.add_lt_add_right h N
  let A' : PacketRegimeWitness C := reindex A (fun a => a + N) shift
  have ord : Tendsto (fun a (i : Fin n) => eraseGraphState (A'.point a) (Fin.castAdd k i)) atTop (𝓝 b) :=
    erased_ordinary_tendsto A'
  obtain ⟨s, mono, regime⟩ := regimeAt_of_free_near A' D (fun a => eraseGraphState (A'.point a))
    (fun a => hN _ (Nat.le_add_left N a)) ord (E := 0) fun a i => by
      simp only [eraseGraphState, Fin.append_right, sub_self, abs_zero, le_refl]
  exact ⟨fun a => s a + N, fun _ _ h => Nat.add_lt_add_right (mono h) N, regime⟩

end Erased

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The anchors of every regime of the context with the unknowns erased lie in the room of the graph on a tail.
Source: `02-flags.tex:51–71,467–493`; `04-calculus.tex:675–687`. -/
theorem eventually_erased_room_of (A : PacketRegimeWitness S.context) :
    ∀ᶠ a in atTop, eraseGraphState (A.point a) ∈ G.graph.realDomain := by
  have ordinary : ∀ᶠ a in atTop, packetOrdinaryInput (eraseGraphState (A.point a)) ∈ G.graph.ordinaryDomain :=
    (erased_ordinary_tendsto A).eventually (G.graph.ordinary_open.mem_nhds G.graph.ordinary_contains)
  filter_upwards [ordinary, saturated_farFree A.flag_saturated G.level] with a h₁ h₂
  refine ⟨h₁, ?_⟩
  rw [G.graph_freeDomain]
  refine ⟨erased_free_room A a, ?_⟩
  rw [erased_free A a]
  exact h₂

/-- The anchors of the context with the unknowns erased lie in the room of the graph on a tail.
Source: `02-flags.tex:51–71,467–493`; `04-calculus.tex:675–687`. -/
theorem eventually_erased_room :
    ∀ᶠ a in atTop, eraseGraphState (S.contextData.regime.point a) ∈ G.graph.realDomain :=
  G.eventually_erased_room_of S.contextData.regime

/-- Every regime of the context, with the unknowns erased, is eventually in the room of every core whose room holds
the room of the graph. Source: `02-flags.tex:51–71,467–493`; `04-calculus.tex:210–241,675–687,943–953`. -/
theorem roomCofinal_of_room {T₂ : Type} (D : PacketCore T₂ F n b) (room : G.graph.realDomain ⊆ D.realDomain) :
    Stage.RoomCofinal S.context D :=
  fun A => (G.eventually_erased_room_of A).mono fun _ h => room h

/-- Every regime of the context, with the unknowns erased, is eventually in the room of the solved slot of an old
scalar. Source: `04-calculus.tex:210–241,675–687,943–953`. -/
theorem slotCore_cofinal (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    Stage.RoomCofinal S.context (G.slotCore Q restrict inside) :=
  G.roomCofinal_of_room _ fun _ h => h

/-- Every core whose room holds the room of the graph has a regime along the erased anchors of the context.
Source: `02-flags.tex:192–259`; `04-calculus.tex:210–241,1107–1137`. -/
theorem regimeAt_of_room {T₂ : Type} (D : PacketCore T₂ F n b) (room : G.graph.realDomain ⊆ D.realDomain) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt D (fun a => eraseGraphState (S.contextData.regime.point (s a))) :=
  regimeAt_erased S.contextData.regime D (G.eventually_erased_room.mono fun _ h => room h)

/-- The solved slot of an old scalar has a regime along the erased anchors of the context.
Source: `04-calculus.tex:210–241,1107–1137`. -/
theorem slotCore_regimeAt (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt (G.slotCore Q restrict inside) (fun a => eraseGraphState (S.contextData.regime.point (s a))) :=
  G.regimeAt_of_room _ fun _ h => h

/-- The solved slot of an old scalar has a regime witness. -/
theorem slotCore_regime (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    Nonempty (PacketRegimeWitness (G.slotCore Q restrict inside)) := by
  obtain ⟨_, _, B, _⟩ := G.slotCore_regimeAt Q restrict inside
  exact ⟨B⟩

/-- The solved slot of an old scalar pulled by label has a regime along the erased anchors of the context.
Source: `04-calculus.tex:210–241,1107–1137`. -/
theorem labelSlot_regimeAt (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core) (Φ : Stage.LabelFunctions G.graph Q.core.toPacketAtlas)
    (Ψ : ∀ l, Stage.LabelFunctions G.graph (Q.core.backgroundAtlas l))
    (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (Q.core.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
    (positive : ∀ l, (Ψ l).tree.array.IsPositive)
    (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt (G.labelSlot Q restrict Φ Ψ zero positive nonnegative inside)
        (fun a => eraseGraphState (S.contextData.regime.point (s a))) :=
  G.regimeAt_of_room _ fun _ h => h

end SheetGraph

#print axioms regimeAt_erased
#print axioms SheetGraph.eventually_erased_room_of
#print axioms SheetGraph.eventually_erased_room
#print axioms SheetGraph.roomCofinal_of_room
#print axioms SheetGraph.slotCore_cofinal
#print axioms SheetGraph.slotCore_regimeAt
#print axioms SheetGraph.slotCore_regime
#print axioms SheetGraph.labelSlot_regimeAt

end Hilbert16.CleanRoom
