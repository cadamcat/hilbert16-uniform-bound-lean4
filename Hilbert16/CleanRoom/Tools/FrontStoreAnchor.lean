import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.ComposedRecipeReceipts
import Hilbert16.CleanRoom.Tools.FrontRoomFlag
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.IncludedComposition
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RepeatedStartAncestor
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.StageStart
/-! # A comparison with the flag down beneath a comparison with the flag up

With the flag up, the front chart of a closed start may hold stores, and the
first charts of its composites are then compared only after a front run with
stores. A comparison is anchored when beneath it lies a weak closed start with
the flag down: from an earlier stage of its old chart to an earlier stage of
its new chart, with the same insertion, such that every front run of the old
chart ends at or before the old stage of the anchor. The first charts of an
anchored comparison, and of every closed start with the flag down composed with
it, are then compared after a front run without stores: the front chart of the
anchor, or the chart matched to the front chart of the closed start along the
anchor.

A weak closed start with the flag down is its own anchor. A store on the new
chart alone keeps the anchor, and so does a later comparison with the same
insertion whose old chart passes the old chart of the first by an operation
which does not open.
Source: `05-elimination.tex:233–239,598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A front run of a chart which reaches the length of an earlier chart, where
the chart holds an operation which does not open, ends at or before that
earlier chart. -/
theorem Endpoint.Earlier.of_front_head {Q I Z : Endpoint source} (hQ : Q.Earlier Z)
    (front : ∀ i ∈ Q.instructions, i.Front ∨ i = .adjust) (hI : I.Earlier Z) {i : Instruction}
    (head : Z.instructions[I.path.length]? = some i) (no : ¬ i.Opens) : Q.Earlier I := by
  by_cases le : Q.path.length ≤ I.path.length
  · exact hQ.of_length hI le
  · exfalso
    have get : (Z.instructions.take Q.path.length)[I.path.length]? = some i := by
      rw [List.getElem?_take_of_lt (by omega)]
      exact head
    have mem : i ∈ Q.instructions := by
      rw [← hQ.instructions_eq]
      exact List.mem_of_getElem? get
    apply no
    rcases front i mem with h | h
    · cases i <;> simp_all [Instruction.Front, Instruction.Opens]
    · rw [h]
      trivial

namespace Retention

/-- A comparison is anchored when beneath it lies a weak closed start with the
flag down, from an earlier stage of its old chart to an earlier stage of its new
chart, with the same insertion, and every front run of the old chart ends at or
before the old stage of the anchor. -/
def Anchored {I K : Endpoint source} (p : Retention I K) : Prop :=
  ∃ (J₀ J₁ : Endpoint source) (a : Retention J₀ J₁) (t : ℕ → ℕ) (strict : Bool),
    a.ClosedThrough (flag := .keep) t strict ∧ J₀.Earlier I ∧ J₁.Earlier K ∧ p.sameInsertion a ∧
      ∀ Q : Endpoint source, Q.FrontOf I → Q.Earlier J₀

/-- A weak closed start with the flag down is its own anchor. -/
theorem ClosedThrough.anchored {I K : Endpoint source} {p : Retention I K} {t : ℕ → ℕ} {strict : Bool}
    (h : p.ClosedThrough (flag := .keep) t strict) : p.Anchored := by
  have pass : p.Passive := (h.1 : p.FrontStage t).2.1
  exact ⟨I, K, p, t, strict, h, Or.inl rfl, Or.inl rfl, ⟨HEq.rfl, HEq.rfl, pass, rfl⟩,
    fun _ hQ => hQ.1⟩

/-- The first charts of an anchored comparison are compared after a front run
without stores: at the front chart of the anchor. -/
theorem Anchored.firstCompared {I K : Endpoint source} {p : Retention I K} (h : p.Anchored) :
    p.FirstCompared := by
  obtain ⟨J₀, J₁, a, t, strict, closed, past, later, same, _⟩ := h
  obtain ⟨_, _, _, _, ⟨Q, g, ⟨QD, Qfront⟩, fm, insg, _⟩, _⟩ := (closed.1 : a.FrontStage t)
  have key : ∀ {X₁ X₂ : Endpoint source} (_ : X₁ = X₂) (g : Retention X₁ Q), g.FrontMatch →
      p.sameInsertion g → ∃ g' : Retention X₂ Q, g'.FrontMatch ∧ p.sameInsertion g' := by
    intro X₁ X₂ e g c d
    subst e
    exact ⟨g, c, d⟩
  obtain ⟨g', fm', ins'⟩ := key past.first_eq g fm (sameInsertion_trans same insg)
  exact ⟨Q, g', ⟨QD.trans later, Qfront⟩, fm', ins'⟩

/-- A closed start with the flag down composed with an anchored comparison
compares its first charts after a front run without stores: at the chart
matched, along the anchor, to the front chart of the closed start. -/
theorem Anchored.firstCompared_compose {D I K : Endpoint source} {c : Retention D I} {p : Retention I K}
    {s : ℕ → ℕ} {strict' : Bool} (hc : c.Closed (flag := .keep) s strict') (h : p.Anchored) :
    (c.compose p).FirstCompared := by
  cases hc with
  | unchanged _ => exact h.firstCompared
  | stage here _ =>
    obtain ⟨J₀, J₁, a, t, strict, closed, _, later, same, inJ⟩ := h
    obtain ⟨_, _, _, _, ⟨Q, g, ⟨hQ, frontQ⟩, match₁, ins₁, _⟩, _⟩ := (here : c.FrontStage s)
    have QJ : Q.Earlier J₀ := inJ Q ⟨hQ, frontQ⟩
    obtain ⟨J', b, h', _, _, roomH, insH, _⟩ :=
      Closed.ancestor (closed.1 : a.FrontStage t) closed.2.1.allow_last QJ
    obtain ⟨frontJ', matchH, inclH⟩ := roomH frontQ
    exact ⟨J', g.compose h', ⟨b.trans later, frontJ'⟩, FrontMatch.compose_included match₁ matchH inclH,
      ins₁.compose (sameInsertion_trans same insH) D.first_earlier hQ (b.trans later)⟩

/-- A closed start with either flag whose comparison is anchored starts a
segment. -/
theorem Anchored.starts {flag : StoreFlag} {I K : Endpoint source} {p : Retention I K} {s : ℕ → ℕ}
    {strict : Bool} (closed : p.Closed s strict) (h : p.Anchored) : p.Starts s :=
  Closed.starts_of_firstCompared closed h.firstCompared

section Store

variable {E D : Endpoint source} {p : Retention E D}
  (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
  (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
  (can : Stage.canStore D.slots D.anchors f ok)

set_option backward.isDefEq.respectTransparency false in
/-- A store on the new chart alone keeps the anchor. -/
theorem Anchored.storeRight (h : p.Anchored) : (p.storeRight f adm ok pos can).Anchored := by
  obtain ⟨J₀, J₁, a, t, strict, closed, past, later, same, inJ⟩ := h
  exact ⟨J₀, J₁, a, t, strict, closed, past, later.trans (rightStored_earlier f adm ok pos can),
    ⟨same.1, same.2.1, same.2.2.1, same.2.2.2⟩, inJ⟩

end Store

/-- A later comparison with the same insertion keeps the anchor, when its old
chart passes the old chart of the first by an operation which does not open. -/
theorem Anchored.descend {I K I' K' : Endpoint source} {p : Retention I K} (h : p.Anchored)
    {out : Retention I' K'} (same : out.sameInsertion p) (old : I.Earlier I') (new : K.Earlier K')
    {i : Instruction} (head : I'.instructions[I.path.length]? = some i) (no : ¬ i.Opens) : out.Anchored := by
  obtain ⟨J₀, J₁, a, t, strict, closed, past, later, same₀, inJ⟩ := h
  exact ⟨J₀, J₁, a, t, strict, closed, past.trans old, later.trans new, sameInsertion_trans same same₀,
    fun Q hQ => inJ Q ⟨Endpoint.Earlier.of_front_head hQ.1 hQ.2 old head no, hQ.2⟩⟩

end Retention

#print axioms Endpoint.Earlier.of_front_head
#print axioms Retention.ClosedThrough.anchored
#print axioms Retention.Anchored.firstCompared
#print axioms Retention.Anchored.firstCompared_compose
#print axioms Retention.Anchored.starts
#print axioms Retention.Anchored.storeRight
#print axioms Retention.Anchored.descend

end Hilbert16.CleanRoom
