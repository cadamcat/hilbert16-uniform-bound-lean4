import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedGrowthPrice
import Hilbert16.CleanRoom.Calculus.SolvedGrowthTailControls
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.OwningArrays
/-! # The finite plan of owning tails for solved growth

The kept item sets supply the pair of tail requests at any finite
derivative order. A working reply pays the smaller growth requests by
reserving the demand lengths and controls of its finitely many parts
at the finitely many orders they can read.
Source: `03-separation.tex:91–112,191–205`; `04-calculus.tex:95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}

/-- The two kept requests and their coverage for each part of the old
items of a solved member. -/
structure MemberGrowthTails (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) where
  pair : ∀ T bands (d : ℕ) (j : Fin m) (i : Fin q) (im : Bool),
    KeptTailPair (contextSymbols S j (unknownDerivativeSlot n k i im)) (M.paidSymbolSet J T bands)
  words : ∀ T bands d j i im (w : List (ComplexDerivativeSlot ((n + q) + k))),
    w.length ≤ d → w ∈ (pair T bands d j i im).growth.derivatives
  labels : ∀ T bands d j i im s,
    itemLabels (contextSymbols S) (memberAtlas (old e).core s) (memberClean (X.clean e) s) T (.symbol j i im) ⊆
      (pair T bands d j i im).growth.labels
  steps : ∀ T bands d j i im τ, τ ∈ symbolTransitions (nodeBudgets (M.β J)) T j i im bands →
    τ ∈ (pair T bands d j i im).step.transitions

namespace MemberSetting

variable (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)

/-- The members' existing kept tails pay the growth plans. -/
def growthTails : MemberGrowthTails M J := by
  classical
  choose R Q hR hQ ext guard joins words labels steps keptR keptQ using M.paidTails J
  refine ⟨fun T bands d j i im => ⟨R T bands d j i im, Q T bands d j i im, hR _ _ _ _ _ _, hQ _ _ _ _ _ _,
    ext _ _ _ _ _ _, guard _ _ _ _ _ _, joins _ _ _ _ _ _, keptR _ _ _ _ _ _, keptQ _ _ _ _ _ _⟩, words, ?_, steps⟩
  intro T bands d j i im s
  cases s <;> exact labels T bands d j i im _

end MemberSetting

namespace MemberGrowthTails

variable {M : MemberSetting X e} {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} (Tails : MemberGrowthTails M J)

/-- The smaller tail request whose price the atlas growth reads. -/
def growthRequest (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) (d : ℕ) (j : Fin m) (i : Fin q) (im : Bool) :
    {Q : PacketRequest m (n + q) k (Fin.append b u) // TailRequest j Q} :=
  ⟨(Tails.pair T bands d j i im).growth, (Tails.pair T bands d j i im).growthTail⟩

set_option maxHeartbeats 1000000 in
/-- One finite reservation covers the words, orders and side needs of
the tails at every part of the working request and every smaller order. -/
theorem exists_control_bounds (W : PacketRequest m n k b) (N : ℕ) (g : PacketRequest m (n + q) k (Fin.append b u) → ℝ) :
    ∃ B L : ℕ, ∀ (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)), (T, bands) ∈ partsOf (M.oldItems J) W →
      ∀ d ≤ N, ∀ (j : Fin m) (i : Fin q) (im : Bool),
        (Tails.pair T bands d j i im).demandLength ≤ B ∧ (Tails.pair T bands d j i im).controlBound g ≤ L := by
  let parts := partsOf (M.oldItems J) W
  let Index := Fin parts.length × Fin (N + 1) × Fin m × Fin q × Bool
  letI : Fintype Index := inferInstanceAs (Fintype (Fin parts.length × Fin (N + 1) × Fin m × Fin q × Bool))
  let words (x : Index) := (Tails.pair (parts.get x.1).1 (parts.get x.1).2 x.2.1.val x.2.2.1 x.2.2.2.1 x.2.2.2.2).demandLength
  let controls (x : Index) := (Tails.pair (parts.get x.1).1 (parts.get x.1).2 x.2.1.val x.2.2.1 x.2.2.2.1 x.2.2.2.2).controlBound g
  refine ⟨Finset.univ.sup words, Finset.univ.sup controls, fun T bands mem d le j i im => ?_⟩
  have membership : (T, bands) ∈ parts := mem
  obtain ⟨p, hp⟩ := List.mem_iff_get.mp membership
  let x : Index := (p, ⟨d, Nat.lt_succ_iff.mpr le⟩, j, i, im)
  have length := Finset.le_sup (f := words) (Finset.mem_univ x)
  have level := Finset.le_sup (f := controls) (Finset.mem_univ x)
  change (Tails.pair (parts.get p).1 (parts.get p).2 d j i im).demandLength ≤ Finset.univ.sup words at length
  change (Tails.pair (parts.get p).1 (parts.get p).2 d j i im).controlBound g ≤ Finset.univ.sup controls at level
  rw [hp] at length level
  exact ⟨length, level⟩

end MemberGrowthTails

#print axioms MemberSetting.growthTails
#print axioms MemberGrowthTails.exists_control_bounds

end Hilbert16.CleanRoom.Series
