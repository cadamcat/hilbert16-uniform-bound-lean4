import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails.RawTaylorCoefficientTail
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestImplicitTerminalRules
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact zero-exponent extraction on nonnegative raw prefixes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {s : Fin (m+1)} {U : LaterTailAtlas Tag F (n+q) (Fin.append b u) s}
  {j : Fin m}

/-- The selected original zero-child tail is exactly the formal owning
slice when the original raw children are all nonnegative. -/
theorem RawTaylorCoefficientTail.zero_slice (K : RawTaylorCoefficientTail S U j 0 0)
    (sign : Bool) (nonnegative : ∀ a ∈ U.tree.children sign j 0, 0 ≤ a) :
    (K.atlas.tree.array sign).toHahnSeries = owningSlice j 0 (U.tree.array sign).toHahnSeries := by
  apply HahnSeries.ext
  funext ν
  rw [owningSlice_coeff]
  by_cases earlier : ∀ l : Fin m, l.val ≤ j.val → exponentCoordinates m ν l = 0
  · rw [if_pos earlier]
    have update : Function.update (exponentCoordinates m ν) j 0 = exponentCoordinates m ν := by
      rw [← earlier j le_rfl]
      exact Function.update_eq_self _ _
    rw [update,exponentOfCoordinates_coordinates]
    have valid : IsLaterTailLabel (owningTailStart j) (PacketLabel.leaf m (exponentCoordinates m ν)) := by
      refine ⟨by have hj := j.isLt; change j.val+1 ≤ m; omega,?_⟩
      intro l below
      exact earlier l (by change l.val < j.val+1 at below; omega)
    change (K.atlas.tree.array sign).coeff ν = (U.tree.array sign).coeff ν
    simpa only [exponentOfCoordinates_coordinates] using K.zero_coefficient rfl rfl sign nonnegative
      (exponentCoordinates m ν) valid
  · rw [if_neg earlier]
    by_contra hn
    exact earlier (fun l hl => K.atlas.earlier_zero sign ν hn l (by change l.val < j.val+1; omega))

variable {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}

/-- At every reached zero prefix, the selected library's zero child has
the exact formal slice whenever the raw owning support is nonnegative. -/
theorem OldImplicitTailLibrary.zero_child_slice (L : OldImplicitTailLibrary S tails basis)
    (i : L.Index) (j : Fin m) (start : L.start i = j.castSucc) (sign : Bool)
    (nonnegative : ∀ a ∈ (L.atlas i).tree.children sign j 0, 0 ≤ a) :
    ((L.atlas (L.childIndex i j start 0)).tree.array sign).toHahnSeries =
      owningSlice j 0 ((L.atlas i).tree.array sign).toHahnSeries := by
  have valid : IsLaterTailLabel (L.start i) ⟨j.castSucc,0⟩ := ⟨by rw [start],fun _ _ => rfl⟩
  let K := L.coefficient i j 0 valid 0
  have tree : (L.atlas (L.childIndex i j start 0)).tree = K.atlas.tree :=
    LaterTailAtlas.tree_of_heq (L.coefficient_start i j 0 valid 0) (L.coefficient_atlas i j 0 valid 0)
  rw [tree]
  exact K.zero_slice sign nonnegative

#print axioms RawTaylorCoefficientTail.zero_slice
#print axioms OldImplicitTailLibrary.zero_child_slice

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
  {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
  {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
  {LU : OldImplicitTailLibrary SU tailsU basisU} {LW : OldImplicitTailLibrary SW tailsW basisW}

/-- The zero-exponent retained rule holds at every nonnegative original
raw prefix, using only the actual zero-child receipt and formal slice. -/
theorem oldTailRetainedRule_zero_nonnegative
    (i : LU.Index) (i' : LW.Index) (pair : p.OldTailPaired LU LW π base i i')
    (j : Fin E.m) (oldStart : LU.start i = j.castSucc) (newStart : LW.start i' = (p.node j).castSucc)
    (oldNonnegative : ∀ sign a, a ∈ (LU.atlas i).tree.children sign j 0 → 0 ≤ a)
    (newNonnegative : ∀ sign a, a ∈ (LW.atlas i').tree.children sign (p.node j) 0 → 0 ≤ a) :
    p.OldTailArrays LU LW π base (LU.childIndex i j oldStart 0) (LW.childIndex i' (p.node j) newStart 0) := by
  have series := (p.independentArrays_iff_series π base _ _).mp pair.2
  apply (p.independentArrays_iff_series π base _ _).mpr
  intro sign
  rw [LU.zero_child_slice i j oldStart sign (oldNonnegative sign),
    LW.zero_child_slice i' (p.node j) newStart sign (newNonnegative sign),series sign,
    p.independentReindex_owningSlice π base]

/-- The zero exponent at a fresh nonnegative raw band gives the same
old tail, as all retained earlier coordinates have already been reset. -/
theorem oldTailInsertedRule_zero_nonnegative
    (i : LU.Index) (i' : LW.Index) (pair : p.OldTailPaired LU LW π base i i')
    (j : Fin D.m) (fresh : j ∉ range p.node) (start : LW.start i' = j.castSucc)
    (nonnegative : ∀ sign a, a ∈ (LW.atlas i').tree.children sign j 0 → 0 ≤ a) :
    p.OldTailArrays LU LW π base i (LW.childIndex i' j start 0) := by
  have series := (p.independentArrays_iff_series π base _ _).mp pair.2
  apply (p.independentArrays_iff_series π base _ _).mpr
  intro sign
  rw [LW.zero_child_slice i' j start sign (nonnegative sign),series sign]
  apply p.independentReindex_owningSlice_inserted_zero π base j fresh
  intro ν hn l hl
  have ne : (p.node l).val ≠ j.val := fun eq => fresh ⟨l,Fin.ext eq⟩
  have earlier : l.val < (LU.start i).val := (pair.1 l).mpr (by rw [start]; change (p.node l).val < j.val; omega)
  exact (LU.atlas i).earlier_zero sign ν hn l earlier

#print axioms oldTailRetainedRule_zero_nonnegative
#print axioms oldTailInsertedRule_zero_nonnegative

end Hilbert16.CleanRoom.Retention
