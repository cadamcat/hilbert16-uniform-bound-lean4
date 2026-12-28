import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFactors
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierPayments
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledParentReservations
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
/-! # The request of one solved member at an entering band

For a new label or transition, the earlier label at the entering
depth is available. For a shallower use, it is the very label of
the use. The factors reserved by that label and the fixed factors
suffice for all the old main and equation items.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,141–158,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (FlagExponent)

variable {m q n k v N : ℕ} {b : Space n} {c : Space N} {x : Fin v} {r : ℕ}
  {W : PacketRequest m n k b} {Q : PacketRequest m N k c} {K : MemberKept m v}

/-- Payment at the preceding request for the base and the labels
at one old member. -/
structure MemberKept.ReservedAt (K : MemberKept m v) (x : Fin v) (W : PacketRequest m n k b)
    (Q : PacketRequest m N k c) : Prop where
  base : (K.base x).In Q
  label : ∀ y ∈ W.labels, (K.label x y).In Q

structure MemberKept.AtEntry (K : MemberKept m v) (x : Fin v) (W : PacketRequest m n k b)
    (Q : PacketRequest m N k c) (r : ℕ) : Prop where
  label : ∀ y : Bool × PacketLabel m, r < y.2.1.val → ListedPrefix W r y → (K.label x y).AtEntry Q r
  use : ∀ w : PacketDomainUse m, ListedPrefix W (min (memberUseLabel w).1.val r) (w.sign, memberUseLabel w) →
    (K.use x w).AtEntry Q r
  transition : ∀ t : TransitionRequest m, r ≤ t.band.val → ListedPrefix W r (signedParent t) →
    (K.transition x t).AtEntry Q r

variable {Tag : Type} {F : FlagSignature m k} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {C : PacketCore Tag F (n + q) (Fin.append b u)}
  {clean : Bool} {e ctx : Fin v} {equation : Fin q → Fin v}
  {symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m}
  {β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ} {O : OldItemsOf m q}
  {free : ∀ T, (symbolSet T []).transitions = []}
  {band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band}

local notation "kept" => MemberKept.ofOld symbols C clean e equation ctx symbolSet β O free band

theorem MemberKept.ReservedAt.factors (paid : (kept).ReservedAt x W Q)
    {z : Bool × PacketLabel m} (mem : z ∈ W.labels) (eq : z.2.1.val = r) :
    ReservedFactors symbols C clean e equation ctx symbolSet β x Q r O.base (O.label z) := by
  subst r
  exact ⟨paid.base, paid.label z mem⟩

theorem MemberKept.atEntry_of_projections (paid : (kept).ReservedAt x W Q)
    (projection : O.AnnouncesPrefixes) (same : ∀ w, O.use w = O.label (w.sign, memberUseLabel w))
    (tails : r < m → x = ctx → ∀ z ∈ W.labels, z.2.1.val = r →
      ∀ T, ProjectsInto T r O.base (O.label z) → ∀ bands : List (Bool × Fin m),
        (∀ a ∈ bands, r ≤ a.2.val) → (symbolSet T bands).AtEntry Q r) :
    (kept).AtEntry x W Q r := by
  constructor
  · intro y deeper earlier
    obtain ⟨z, mem, eq, ext⟩ := earlier
    have includes := projection.of_label ext
    rw [eq] at includes
    exact (paid.factors mem eq).labelCovered includes deeper (fun onCtx =>
      tails (deeper.trans_le (Nat.le_of_lt_succ y.2.1.isLt)) onCtx z mem eq _ includes [] (by simp))
  · intro w earlier
    by_cases small : (memberUseLabel w).1.val ≤ r
    · rw [min_eq_left small] at earlier
      have prior := paid.label _ (earlier.same rfl)
      apply ItemSet.In.atEntry
      change (oldItemSet symbols C clean e equation ctx symbolSet β (O.use w) [] x).In Q
      rw [same]
      exact ItemSet.In.of_parents (T := O.label (w.sign, memberUseLabel w)) (depth := {(memberUseLabel w).1.val})
        (e := e) (equation := equation) (x := x) prior
    · rw [min_eq_right (le_of_not_ge small)] at earlier
      obtain ⟨z, mem, eq, ext⟩ := earlier
      have includes := projection.of_use (w := w) ext
      rw [eq] at includes
      exact (paid.factors mem eq).oldCovered includes (bands := []) (by simp)
        (fun onCtx => tails ((lt_of_not_ge small).trans_le (Nat.le_of_lt_succ (memberUseLabel w).1.isLt)) onCtx z mem eq _ includes [] (by simp))
  · intro t later earlier
    obtain ⟨z, mem, eq, ext⟩ := earlier
    have includes := projection.of_transition ext
    rw [eq] at includes
    have le : ∀ a ∈ [(t.sign, t.band)], r ≤ a.2.val := by simpa using later
    exact (paid.factors mem eq).oldCovered includes le (fun onCtx =>
      tails (later.trans_lt t.band.isLt) onCtx z mem eq _ includes _ le)

#print axioms MemberKept.ReservedAt.factors
#print axioms MemberKept.atEntry_of_projections

end Hilbert16.CleanRoom.Series
