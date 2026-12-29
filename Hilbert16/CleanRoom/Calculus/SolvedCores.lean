import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.CleanRoom.LabelBandDomains
/-! # The cores of a solved list with one global cutoff

The solved scalars are read with one global logistic cutoff and with chosen ordinary domains of their items. These cores are
pulled slots of the graph with the calculated arrays, as the solved slots themselves are: a slot is not asked about its
cutoffs or about the domains of its items. A served chart of a frame is one of every core with this frame, and the law of a
list reads the frame alone.
Source: `03-separation.tex:91–112,174–205`; `04-calculus.tex:46–77,210–241,905–1004,1018–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.OrdinaryPacketPackages (sharpCore)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- A core with one global logistic cutoff and with given ordinary domains of its items.
Source: `03-separation.tex:91–112,174–205`; `04-calculus.tex:46–77`. -/
def listedCore {T : Type} (K : PacketCore T F n b) (tag : T) (direction : Fin (n + k)) (lists : ItemDomainLists m n b) :
    PacketCore T F n b :=
  { sharpCore K tag direction with
    transitionDomains := lists.transition
    labelDomains := fun x => lists.label x ++ labelBandDomains lists.use x
    useDomains := lists.use
    transitionDomains_nhds := lists.transition_nhds
    labelDomains_nhds := fun x U h =>
      (List.mem_append.mp h).elim (lists.label_nhds x U)
        (labelBandDomains_valid lists.use lists.use_nhds x U)
    useDomains_nhds := lists.use_nhds
    transitionDomains_open := lists.transition_open
    labelDomains_open := fun x U h =>
      (List.mem_append.mp h).elim (lists.label_open x U)
        (labelBandDomains_valid lists.use lists.use_open x U)
    useDomains_open := lists.use_open
    transitionDomains_budget := lists.transition_budget }

/-- A pulled slot stays one with a global cutoff and with other ordinary domains of its items.
Source: `04-calculus.tex:210–241,905–953,1068–1105`. -/
theorem listedCore_slot {G : LiftedImplicitGraph S R B} {Q : RealPacketField Tag F (n + q) (Fin.append b u)}
    {Z : PacketCore G.Lift F n b} (h : PulledSlot G Q Z) (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b) :
    PulledSlot G Q (listedCore Z tag direction lists) where
  central := h.central
  background := h.background
  logarithm := h.logarithm
  lift := h.lift
  room := h.room
  cofinal := h.cofinal
  forget := h.forget
  real := h.real
  zero := h.zero
  leading := h.leading

theorem listedCore_calculated {G : LiftedImplicitGraph S R B} {Q : RealPacketField Tag F (n + q) (Fin.append b u)}
    {Z : PacketCore G.Lift F n b} (h : CalculatedScalar G Q Z) (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b) :
    CalculatedScalar G Q (listedCore Z tag direction lists) := h

theorem listedCore_backgrounds {G : LiftedImplicitGraph S R B} {Z : PacketCore G.Lift F n b} (h : CalculatedBackgrounds G Z)
    (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b) :
    CalculatedBackgrounds G (listedCore Z tag direction lists) := h

/-! ### One frame -/

section Rebase

open Hilbert16.CleanRoom.JointGrowth

variable {T : Type} {C D : PacketCore T F n b} {ι : Type} {s : ℕ}

/-- Two cores with one frame. Source: `04-calculus.tex:223–241`. -/
structure SameFrame (C D : PacketCore T F n b) : Prop where
  backgroundAtlas : C.backgroundAtlas = D.backgroundAtlas
  background : C.background = D.background
  logarithm : C.logarithm = D.logarithm
  realLift : C.realLift = D.realLift
  freeDomain : C.freeDomain = D.freeDomain
  realDomain : D.realDomain ⊆ C.realDomain

/-- A scalar over a frame is one over every core with this frame. -/
def SameFrame.atom (h : SameFrame C D) (Y : FrameAtom C) : FrameAtom D where
  core := Y.core
  backgroundAtlas_frame := Y.backgroundAtlas_frame.trans h.backgroundAtlas
  background_frame := Y.background_frame.trans h.background
  logarithm_frame := Y.logarithm_frame.trans h.logarithm
  realLift_frame := Y.realLift_frame.trans h.realLift
  freeDomain_frame := Y.freeDomain_frame.trans h.freeDomain

/-- A served chart of a frame is one of every core with this frame. Source: `04-calculus.tex:46–77,95–127,223–241`. -/
def SameFrame.chart (h : SameFrame C D) (V : ServedChart C) : ServedChart D where
  chart := V.chart
  background := V.background.trans h.background
  logarithm := V.logarithm.trans h.logarithm
  lift x here := (V.lift x (h.realDomain here)).trans (congrFun h.realLift x)
  level := V.level
  level_nonneg := V.level_nonneg
  region := V.region
  slow := V.slow
  served := V.served
  mark := V.mark
  order := V.order
  power := V.power
  room := V.room
  serves_at_power := V.serves_at_power
  first_mark := V.first_mark

theorem SameFrame.carries (h : SameFrame C D) {V : ServedChart C} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} (carried : (h.chart V).Carries A) : V.Carries A :=
  ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩

end Rebase

end Hilbert16.CleanRoom.Series
