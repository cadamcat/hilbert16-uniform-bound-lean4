import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedCentralWorkingBuilder
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The ceilings of a finite part of the solved list

Fix one neighborhood of the ordinary base and the individual prices
at each band. Take the minimum only over the active part. The orders,
reserve and cutoff floor of a trial can still vary with its full demand.
Source: `03-separation.tex:132–147,191–205`, `04-calculus.tex:34–77,417–429,494–537,943–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

structure TrialPrices (m k v : ℕ) {n : ℕ} (b : Space n) where
  area : Set (ComplexSpace n)
  opened : IsOpen area
  centre : Blueprint.complexify b ∈ area
  cost : Fin v → PacketRequest m n k b → Fin m → ℝ
  positive : ∀ e R j, 0 < cost e R j
  same : ∀ e {R Q : PacketRequest m n k b} {j}, (∀ t : TransitionRequest m, t.band = j → (t ∈ R.transitions ↔ t ∈ Q.transitions)) →
    cost e R j = cost e Q j

namespace TrialPrices

variable (A : TrialPrices m k v b) {part : Set (Fin v)} (active : part.Nonempty)
  (items : Fin v → PacketRequest m n k b)

open scoped Classical in
def ceiling (active : part.Nonempty) (items : Fin v → PacketRequest m n k b) (j : Fin m) : ℝ :=
  (Finset.univ.filter fun e => e ∈ part).inf'
    (by obtain ⟨e, he⟩ := active; exact ⟨e, by simp [he]⟩) (fun e => A.cost e (items e) j)

theorem ceiling_pos (j : Fin m) : 0 < A.ceiling active items j :=
  (Finset.lt_inf'_iff _).mpr fun e _ => A.positive e (items e) j

theorem ceiling_le (e : Fin v) (he : e ∈ part) (j : Fin m) :
    A.ceiling active items j ≤ A.cost e (items e) j := by
  classical
  exact Finset.inf'_le _ (show e ∈ Finset.univ.filter fun x => x ∈ part by simp [he])

open scoped Classical in
theorem le_ceiling (j : Fin m) {r : ℝ} (pay : ∀ e ∈ part, r ≤ A.cost e (items e) j) :
    r ≤ A.ceiling active items j :=
  (Finset.le_inf'_iff _ _).mpr fun e he => pay e (Finset.mem_filter.mp he).2

end TrialPrices

variable {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context K}
  {old : Fin v → FrameAtom K} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {Gx : SheetGraph Xw L weight} {D : PreparedListAnswerData (V.restrict cut) old g}
  {C' : PacketCore Gx.graph.Lift F n b} {V' : ServedChart C'} {X : SolvedMembers Gx.graph old C'}
  {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}

def CommonTrialBuilder (D : PreparedListAnswerData (V.restrict cut) old g)
    (Gx : SheetGraph Xw L weight) (X : SolvedMembers Gx.graph old C') (V' : ServedChart C')
    (growth : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v) (A : TrialPrices m k v b) : Prop :=
  ∀ (part : Set (Fin v)) (active : part.Nonempty) (items : Fin v → PacketRequest m n k b),
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
      (∀ x, kept.Holds items part x (need x)) ∧
      ∀ controls : ScheduledReplyControls (V.restrict cut),
        ∃ (readOrder : ℕ → ℕ) (floor : ℝ), 0 < floor ∧
          PreparedCentralWorkingSelectionWithReserve D Gx X V' (fun _ Q => max Q.jetOrder Q.taylorOrder)
            growth kept part true items need level powers (fun _ => A.ceiling active items)
            readOrder True (some controls) floor A.area A.area True

theorem PreparedCentralWorkingSelectionWithReserve.narrow
    {T : Type} {key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T}
    {part : Set (Fin v)} {bounded : Bool} {items : Fin v → PacketRequest m n k b}
    {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
    {level : ℕ} {powers : List ℕ} {cap small : T → Fin m → ℝ} {readOrder : ℕ → ℕ}
    {bound : Prop} {schedule : Option (ScheduledReplyControls (V.restrict cut))} {floor : ℝ}
    {inner outer : Set (ComplexSpace n)} {uniform enabled : Prop}
    (service : PreparedCentralWorkingSelectionWithReserve D Gx X V' key growth kept part bounded items need
      level powers cap readOrder bound schedule floor inner outer uniform)
    (keep : enabled → uniform) (le : ∀ t j, small t j ≤ cap t j) :
    PreparedCentralWorkingSelectionWithReserve D Gx X V' key growth kept part bounded items need
      level powers small readOrder bound schedule floor inner outer enabled := by
  intro B
  obtain ⟨zone, openZone, inZone, contain, read⟩ := service B
  refine ⟨zone, openZone, inZone, contain, fun model => ?_⟩
  obtain ⟨near, jets, reserve, opened, centre, sub, fit, order, charge, mono, pos, serve⟩ := read model
  exact ⟨near, jets, reserve, opened, centre, sub, fit, order, fun h => charge (keep h), mono, pos,
    fun a on demand jet taylor same safe below =>
      serve a on demand jet taylor same safe (fun j => (below j).trans (le _ j))⟩

#print axioms TrialPrices.ceiling_pos
#print axioms TrialPrices.ceiling_le
#print axioms TrialPrices.le_ceiling
#print axioms PreparedCentralWorkingSelectionWithReserve.narrow

end Hilbert16.CleanRoom.Series
