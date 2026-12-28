import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.FramePolynomial.Atom
/-! # The rules of the law of a list

The law of a list over a served chart with one ceiling of the angles (`ListedLaw`) passes to a polynomial
(`ListedLaw.polynomial`) and to a monomial (`ListedLaw.monomial`) of the members, to an ordinary coordinate of the frame
(`ListedLaw.coordinate`), to the recut of the list to smaller rooms (`ListedLaw.recut`) and to every part of the list
which keeps the frame (`ListedLaw.select`): the same chart, ceiling and regime serve the new list.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,223–241,245–354,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The law of a list passes to a polynomial in its members. -/
theorem ListedLaw.polynomial {Y : Fin v → FrameAtom C} (h : ListedLaw C Y) (X : PacketTuple C s)
    (p : PacketPolynomial s) (context : Fin v) (isContext : (Y context).core = C) (input : Fin s → Fin v)
    (isInput : ∀ i, (Y (input i)).core = X.core i) :
    ListedLaw C (Fin.snoc (α := fun _ => FrameAtom C) Y (framePolyAtom X p)) := by
  obtain ⟨V, near, order, law, one, regime, c₀, core⟩ := h
  refine ⟨V, near, order, law.polynomial X p context isContext input isInput, one, regime, Fin.castSucc c₀, ?_⟩
  rw [Fin.snoc_castSucc]
  exact core

/-- The law of a list passes to a monomial in the scales of a member. -/
theorem ListedLaw.monomial {Y : Fin v → FrameAtom C} (h : ListedLaw C Y) (member : Fin v) (γ : Space m) :
    ListedLaw C (Fin.snoc (α := fun _ => FrameAtom C) Y (monomialAtom (Y member) γ)) := by
  obtain ⟨V, near, order, law, one, regime, c₀, core⟩ := h
  refine ⟨V, near, order, law.monomial member γ, one, regime, Fin.castSucc c₀, ?_⟩
  rw [Fin.snoc_castSucc]
  exact core

/-- The law of a list passes to an ordinary coordinate of the frame. -/
theorem ListedLaw.coordinate (P : RealPacketField Tag F n b) {Y : Fin v → FrameAtom P.core} (h : ListedLaw P.core Y)
    (j : Fin n) : ListedLaw P.core (Fin.snoc (α := fun _ => FrameAtom P.core) Y (coordinateAtom P j)) := by
  obtain ⟨V, near, order, law, one, regime, c₀, core⟩ := h
  refine ⟨V, near, order, law.coordinate P c₀ core j, one, regime, Fin.castSucc c₀, ?_⟩
  rw [Fin.snoc_castSucc]
  exact core

/-- The law of a list passes to the recut of the list to smaller rooms, with a regime of the recut frame. -/
theorem ListedLaw.recut {Y : Fin v → FrameAtom C} (h : ListedLaw C Y) {U : Set (Space n)} {X : Set (Space k)}
    (context : Inside C U X) (inside : ∀ e, Inside (Y e).core U X) (nonempty : X.Nonempty)
    (regime : Nonempty (PacketRegimeWitness (Hilbert16.CleanRoom.recut C U X context))) :
    ListedLaw (Hilbert16.CleanRoom.recut C U X context) fun e => recutAtom (Y e) context (inside e) := by
  obtain ⟨V, near, order, law, one, -, c₀, core⟩ := h
  have same : ∀ (K : PacketCore Tag F n b) (hK : Inside K U X), K = C →
      Hilbert16.CleanRoom.recut K U X hK = Hilbert16.CleanRoom.recut C U X context := by
    intro K hK h
    subst h
    rfl
  exact ⟨V.recut context, near, order, law.recut context inside nonempty, one, regime, c₀, same _ (inside c₀) core⟩

/-- The law of a list passes to every part of the list which keeps the frame. -/
theorem ListedLaw.select {Y : Fin v → FrameAtom C} (h : ListedLaw C Y) {u : ℕ} (index : Fin u ↪ Fin v)
    (frame : ∃ c, (Y (index c)).core = C) : ListedLaw C fun e => Y (index e) := by
  obtain ⟨V, near, order, law, one, regime, -, -⟩ := h
  exact ⟨V, near, order, law.select index, one, regime, frame⟩

#print axioms ListedLaw.polynomial
#print axioms ListedLaw.monomial
#print axioms ListedLaw.coordinate
#print axioms ListedLaw.recut
#print axioms ListedLaw.select

end Hilbert16.CleanRoom.JointGrowth
