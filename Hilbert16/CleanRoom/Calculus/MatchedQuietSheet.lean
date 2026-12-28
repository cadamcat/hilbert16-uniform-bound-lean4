import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.EnteringJointColumnPayments
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.QuietSheetColumn
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootAtlasPayments
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedMemberAtlas
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.Retest.PrefixSupport
/-! # The common old reply at a matched safe column

A safe column of the selected old reply bounds the old member,
its backgrounds and the equations at the same marked input.
The context's tails supply the remaining owning symbols.
Source: `03-separation.tex:149–205`;
`04-calculus.tex:101–127,223–241,905–977,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {W : ListRequest m (n + q) k v (Fin.append b u)}
  {ι : Type} {A : ControlledPacketTests F (Fin.append b u) W.controls ι} {L : Fin v → FrameAtom Co}
  {Q : PacketRequest m n k b} {T : PacketTest F n b Q} {mark : Bool → Fin m → G.Lift}
  {e : Fin v} {clean : Bool} {s : Option (Fin m)} {i : ι} {column : ℝ} {sign : Bool} {j : Fin m}
  {z : ℂ} {t : Finset (OldItem m q)} {N : ℕ} {c C K size mass : ℝ}

/-- Assemble the column read while retaining the representative and
defect bounds already paid by the ordinary interpolation trials. -/
theorem quietSheet_of_matched_column (J : OwnEstimates W A L)
    (sht : VectorRepresentativeAt (G.atDepth sign j.castSucc) (mark sign j) (T.input z))
    (prior : SheetReadAt (contextSymbols S) (memberAtlas (rootCore (L e).core) s) (memberClean clean s) t N c C size mass sht)
    (positive : 0 < j.val) (mass0 : 0 ≤ mass) (K0 : 0 ≤ K) (le : C ≤ K)
    (oldPrice : (∑ e, |(J.bounds e).constant|) ≤ K)
    (safe : ∀ e, SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant column)
    (words : ∀ (e : Fin v) (w : List (ComplexDerivativeSlot ((n + q) + k))), w.length ≤ N → w ∈ (W.member e).derivatives)
    (below : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (ready : ∀ e, (A.test i).InWindow (J.bounds e).threshold z.re)
    (point : ColumnPoint (A.test i) column sign j z)
    (tag : ∀ e, (J.evaluation e i).lift sign j = G.erase (mark sign j))
    (input : (A.test i).input z = (G.atDepth sign j.castSucc).graphInput sht.representative (T.input z))
    (scale : (((A.test i).geometry.determination sign j).scale j z).re = ((T.geometry.determination sign j).scale j z).re)
    (equation : Fin q → Fin v) (atlas : ∀ r, (L (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (main : ∀ ν : FlagExponent m, OldItem.raw .main ν ∈ t →
      ν ∈ readLabels (contextSymbols S) (memberAtlas (rootCore (L e).core) s) (memberClean clean s) sign .main j.val →
      match s with
      | none => (sign, (⟨j.castSucc, prefixOf j.castSucc ν⟩ : PacketLabel m)) ∈ (W.member e).labels
      | some l => bandUse l sign j (prefixOf j.castSucc ν) ∈ (W.member e).domainUses)
    (eqs : ∀ r (ν : FlagExponent m), OldItem.raw (.equation r) ν ∈ t →
      ν ∈ readLabels (contextSymbols S) (memberAtlas (rootCore (L e).core) s) (memberClean clean s) sign (.equation r) j.val →
      (sign, (⟨j.castSucc, prefixOf j.castSucc ν⟩ : PacketLabel m)) ∈ (W.member (equation r)).labels)
    (symbols : ∀ p r im (ν : FlagExponent m), OldItem.raw (.symbol p r im) ν ∈ t → Source.At j.val (.symbol p r im : Source m q) →
      ν ∈ readLabels (contextSymbols S) (memberAtlas (rootCore (L e).core) s) (memberClean clean s) sign (.symbol p r im) j.val →
      let f := (contextSymbols S p (unknownDerivativeSlot n k r im)).atlas.raw sign ⟨j.castSucc, prefixOf j.castSucc ν⟩
      LiftedBound f (G.erase (mark sign j)) ((A.test i).input z) N size mass →
        LiftedBound f (G.erase (mark sign j)) ((A.test i).input z) N
          (Real.exp (K * (((A.test i).geometry.determination sign j).scale j z).re)) mass) :
    QuietReadAt (memberAtlas (rootCore (L e).core) s) (memberClean clean s) T mark t N c K sign j z := by
  let price : ℝ := ∑ e, |(J.bounds e).constant|
  let value := (((A.test i).geometry.determination sign j).scale j z).re
  have value0 : 0 ≤ value := ((A.test i).geometry.scale_re_positive le_rfl below.1).le
  have limit (X : ℝ) (h : X ≤ K) : Real.exp (X * value) ≤ Real.exp (K * ((T.geometry.determination sign j).scale j z).re + K) := by
    apply Real.exp_le_exp.mpr
    rw [← scale]
    exact (mul_le_mul_of_nonneg_right h value0).trans (le_add_of_nonneg_right K0)
  obtain ⟨mainPaid, backPaid⟩ := joint_column_raw_payments (size := size) (mass := mass) J safe words below ready point tag input
  refine quietSheet_of_column_sources sht prior le mass0 ?_
  intro src ν hsrc at' label
  dsimp only
  let α := prefixOf j.castSucc ν
  cases src with
  | main =>
    have asked := main ν hsrc label
    cases s with
    | none =>
      change LiftedBound ((rootCore (L e).core).raw sign ⟨j.castSucc, α⟩) _ _ _ _ _ →
        LiftedBound ((rootCore (L e).core).raw sign ⟨j.castSucc, α⟩) _ _ _ _ _
      have root : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 :=
        fun h => (Nat.ne_of_gt positive) (congrArg Fin.val h)
      rw [rootCore_raw_of_ne _ _ root]
      intro bound
      exact (mainPaid e α asked bound).mono le_rfl (limit price oldPrice) le_rfl
    | some l =>
      intro bound
      exact (backPaid e l α asked bound).mono le_rfl (limit price oldPrice) le_rfl
  | equation r =>
    change LiftedBound ((P.equation r).raw sign ⟨j.castSucc, α⟩) _ _ _ _ _ →
      LiftedBound ((P.equation r).raw sign ⟨j.castSucc, α⟩) _ _ _ _ _
    have same := congrArg (fun A : PacketAtlas Tag F (n + q) (Fin.append b u) => A.raw sign ⟨j.castSucc, α⟩) (atlas r)
    rw [← same]
    intro bound
    exact (mainPaid (equation r) α (eqs r ν hsrc label) bound).mono le_rfl (limit price oldPrice) le_rfl
  | symbol p r im =>
    intro bound
    rw [← input] at bound ⊢
    exact (symbols p r im ν hsrc at' label bound).mono le_rfl (limit K le_rfl) le_rfl

#print axioms quietSheet_of_matched_column

end Hilbert16.CleanRoom.Series
