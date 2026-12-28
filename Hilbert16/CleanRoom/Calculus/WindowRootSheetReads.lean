import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootAtlasPayments
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SheetDemands
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.Retest.PrefixSupport
/-! # Sheet estimates after replacing the root by its central function

The bound at the root transfers by equality of the central germ.
All positive-depth labels remain identical.
Source: `04-calculus.tex:90–109,1018–1049,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (FlagExponent)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean sign : Bool} {j : Fin m}
  {items : Finset (OldItem m q)} {N : ℕ} {c K size mass : ℝ} {L : G.Lift} {y : ComplexSpace (n + k)}

private theorem zeroJacobian_onRootAtlas (positive : 0 < m) (t : Tag) (x : ComplexSpace ((n + q) + k)) :
    zeroJacobian (contextSymbols S) (rootAtlas A₀ positive) sign j.castSucc (.full t) x =
      zeroJacobian (contextSymbols S) A₀ sign j.castSucc (.full t) x := by
  rw [zeroJacobian_value, zeroJacobian_value]
  rfl

/-- Normalize the root of one read without changing its sheet. -/
theorem SheetRead.onRootAtlas
    (read : SheetRead (contextSymbols S) A₀ clean items N c K size mass sign j.castSucc L y) (positive : 0 < m) :
    SheetRead (contextSymbols S) (rootAtlas A₀ positive) clean items N c K size mass sign j.castSucc L y := by
  obtain ⟨sheet, read⟩ := read
  refine ⟨sheet, read.solves, ?_, read.jets, fun source ν kept here label => ?_⟩
  · rw [zeroJacobian_onRootAtlas]
    exact read.regular
  have original : ν ∈ readLabels (contextSymbols S) A₀ clean sign source j.castSucc.val := by
    cases source <;> exact label
  have bound := read.raws source ν kept here original
  rw [sourceAtlas_band] at bound ⊢
  cases source with
  | main => exact bound.onRootAtlas positive
  | equation r => exact bound
  | symbol l i im => exact bound

/-- At positive depth the estimate reads the same raw in the original atlas. -/
theorem SheetRead.ofRootAtlas (later : j.val ≠ 0) {positive : 0 < m}
    (read : SheetRead (contextSymbols S) (rootAtlas A₀ positive) clean items N c K size mass sign j.castSucc L y) :
    SheetRead (contextSymbols S) A₀ clean items N c K size mass sign j.castSucc L y := by
  obtain ⟨sheet, read⟩ := read
  refine ⟨sheet, read.solves, ?_, read.jets, fun source ν kept here label => ?_⟩
  · have regular := read.regular
    rwa [zeroJacobian_onRootAtlas] at regular
  have normalized : ν ∈ readLabels (contextSymbols S) (rootAtlas A₀ positive) clean sign source j.castSucc.val := by
    cases source <;> exact label
  have bound := read.raws source ν kept here normalized
  rw [sourceAtlas_band] at bound ⊢
  cases source with
  | main =>
    have h : j.castSucc ≠ (0 : Fin (m + 1)) := fun eq => later (congrArg Fin.val eq)
    change LiftedBound (rootRaw A₀ sign _) _ _ _ _ _ at bound
    rw [rootRaw_of_ne _ _ h] at bound
    exact bound
  | equation r => exact bound
  | symbol l i im => exact bound

variable {C : PacketCore Tag F (n + q) (Fin.append b u)} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι} {mark : ι → Bool → Fin m → G.Lift}
  {H : RateThreshold m} {sizeOn massOn : ι → Bool → Fin m → ℂ → ℝ}

/-- The paired trials can use the normalized root in their prior band
bounds, including when those bounds were proved for the original core. -/
theorem bandsRead_rootCore
    (prior : ∀ s, BandsRead (G := G) (memberAtlas C s) (memberClean clean s) A mark items N H c K sizeOn massOn) :
    ∀ s, BandsRead (G := G) (memberAtlas (rootCore C) s) (memberClean clean s) A mark items N H c K sizeOn massOn := by
  intro s
  cases s with
  | none =>
    intro i sign j z here ready
    exact (prior none i sign j z here ready).onRootAtlas ((Nat.zero_le _).trans_lt C.firstBand.isLt)
  | some l => exact prior (some l)

/-- An expensive point must have a predecessor band. Its normalized
quiet read therefore gives a quiet read of the original member. -/
theorem quietReadAt_ofRootCore {T : PacketTest F n b W} {lift : Bool → Fin m → G.Lift} {z : ℂ}
    (below : z ∈ (T.geometry.room sign j).belowSide)
    (expensive : (((T.geometry.determination sign j).scale j z).re) < T.path.enteringExceptional j)
    (quiet : ∀ s, QuietReadAt (G := G) (memberAtlas (rootCore C) s) (memberClean clean s) T lift items N c K sign j z) :
    ∀ s, QuietReadAt (G := G) (memberAtlas C s) (memberClean clean s) T lift items N c K sign j z := by
  have later : j.val ≠ 0 := by
    intro first
    have noPredecessor : ¬ 0 < j.val := by simp [first]
    have zero : T.path.enteringExceptional j = 0 := dif_neg noPredecessor
    rw [zero] at expensive
    exact (not_lt_of_ge (T.geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ below)).le expensive)
  intro s
  cases s with
  | none =>
    obtain ⟨mass, nonneg, read⟩ := quiet none
    exact ⟨mass, nonneg, read.ofRootAtlas later (positive := (Nat.zero_le _).trans_lt C.firstBand.isLt)⟩
  | some l => exact quiet (some l)

#print axioms bandsRead_rootCore
#print axioms quietReadAt_ofRootCore

end Hilbert16.CleanRoom.Series
