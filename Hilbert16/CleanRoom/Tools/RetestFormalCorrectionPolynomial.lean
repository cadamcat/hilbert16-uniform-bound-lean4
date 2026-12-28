import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestFormalOwningSlices
import Hilbert16.CleanRoom.Tools.RetestFormalRawExtraction
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentUnknownArrays
import Hilbert16.CleanRoom.Tools.RetestOwningPolynomialSeeds
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The entire later formal array of an ambient owning correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

local notation "series" => HahnSeries (FlagExponent m) (ComplexOrdinaryGerm (Fin.append b u))

/-- The constant scalar embedding into the full later series. -/
def tailScalarSeriesHom {d : ℕ} (m : ℕ) (a : Space d) : ℂ →+* HahnSeries (FlagExponent m) (ComplexOrdinaryGerm a) :=
  Retest.CoefficientArray.toHahnSeriesHom.comp ((Retest.CoefficientArray.constantHom m _).comp (tailScalarGermHom a))

/-- The Taylor tensor of an entire original child, before substitution. -/
def formalOwningTensorSeries (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) (a : ℝ) (h : ℕ) (color : Fin h → Fin q) (i : Fin q) : series :=
  if a = 0 ∧ h = 0 then 0 else
    tailScalarSeriesHom m _ (1/(h.factorial : ℂ)) *
      (unknownArrayJet symbols sign (List.ofFn color)
        (owningSliceArray (P.equation i).tree sign j a)).toHahnSeries

/-- The original ambient zero-child Jacobian in the complete formal ring. -/
def formalOwningMatrix (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) : Matrix (Fin q) (Fin q) series :=
  fun row col => formalOwningTensorSeries symbols sign j 0 1 (fun _ => col) row

/-- Each atom belongs to the same full later formal coefficient ring. -/
def formalOwningAtomSeries (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) (inverse : Matrix (Fin q) (Fin q) series) : OwningTaylorAtom q → series
  | .tensor a h color i => formalOwningTensorSeries symbols sign j a h color i
  | .inverse i l => inverse i l

/-- The finite positive-increment recursion evaluated in the entire later
formal coefficient ring, with the original ambient inverse. -/
def formalOwningCorrectionSeries (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) (inverse : Matrix (Fin q) (Fin q) series) (a : ℝ) (i : Fin q) : series :=
  MvPolynomial.eval₂Hom (tailScalarSeriesHom m _) (formalOwningAtomSeries symbols sign j inverse)
    (owningCoefficientPolynomial (fullOwningSeeds P sign j) (owningExponent a) i)

/-- Missing positive seeds have zero complete formal tensors. -/
theorem formalOwningTensorSeries_absent (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) (a : ℝ) (pos : 0 < a) (absent : owningExponent a ∉ (fullOwningSeeds P sign j).support)
    (h : ℕ) (color : Fin h → Fin q) (i : Fin q) :
    formalOwningTensorSeries symbols sign j a h color i = 0 := by
  have missing : a ∉ (P.equation i).tree.children sign j 0 := by
    intro mem
    exact absent ((fullOwningSeeds_mem P sign j (owningExponent a)).mpr ⟨pos,i,mem⟩)
  unfold formalOwningTensorSeries
  rw [if_neg (fun eq => pos.ne' eq.1),owningSliceArray_absent _ _ _ _ missing,unknownArrayJet_zero,
    Retest.CoefficientArray.toHahnSeries_zero,mul_zero]

/-- Outside the positive seed semigroup the entire correction is zero. -/
theorem formalOwningCorrectionSeries_absent (symbols : OwningDerivativeSymbols S.context) (sign : Bool)
    (j : Fin m) (inverse : Matrix (Fin q) (Fin q) series) (a : ℝ) (i : Fin q)
    (absent : owningExponent a ∉ implicitPositiveClosure (fullOwningSeeds P sign j)) :
    formalOwningCorrectionSeries symbols sign j inverse a i = 0 := by
  unfold formalOwningCorrectionSeries
  rw [owningCoefficientPolynomial_zero _ _ absent,map_zero]

#print axioms formalOwningTensorSeries_absent
#print axioms formalOwningCorrectionSeries_absent

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}

local notation "oldSeries" => HahnSeries (FlagExponent E.m) (ComplexOrdinaryGerm (Fin.append E.b u))
local notation "newSeries" => HahnSeries (FlagExponent D.m) (ComplexOrdinaryGerm (Fin.append D.b u))
local notation "reindex" => p.independentReindexSeries π base

/-- The scalar embedding commutes with independent retained input reindexing. -/
theorem independentReindex_scalarSeries :
    (reindex).comp (tailScalarSeriesHom E.m (Fin.append E.b u)) = tailScalarSeriesHom D.m (Fin.append D.b u) := by
  apply RingHom.ext
  intro c
  change reindex ((Retest.CoefficientArray.constantHom E.m _ (tailScalarGerm _ c)).toHahnSeries) =
    (Retest.CoefficientArray.constantHom D.m _ (tailScalarGerm _ c)).toHahnSeries
  exact p.independentReindex_constant π base c

variable (symbolsU : OwningDerivativeSymbols SU.context) (symbolsW : OwningDerivativeSymbols SW.context)


/-- The original ambient tensor arrays compare at every retained band. -/
theorem formalOwningTensorSeries_compare
  (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
  (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
  (sign : Bool) (j : Fin E.m)
  (symbols : ∀ i l imaginary,
    ((symbolsW (p.node l) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
      reindex ((symbolsU l (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries)
    (a : ℝ) (h : ℕ) (color : Fin h → Fin q) (i : Fin q) :
    formalOwningTensorSeries symbolsW sign (p.node j) a h color i =
      reindex (formalOwningTensorSeries symbolsU sign j a h color i) := by
  unfold formalOwningTensorSeries
  split_ifs with zero
  · rw [map_zero]
  · have scalar := DFunLike.congr_fun (p.independentReindex_scalarSeries π base) (1/(h.factorial : ℂ))
    change reindex (tailScalarSeriesHom E.m _ (1/(h.factorial : ℂ))) = tailScalarSeriesHom D.m _ _ at scalar
    rw [map_mul,p.unknownArrayJet_series π base symbolsU symbolsW select sign (List.ofFn color)
      (p.owningSliceArray_retained π base (eqs i) sign j a) symbols,scalar]

/-- The complete ambient Jacobian compares entrywise. -/
theorem formalOwningMatrix_compare
  (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
  (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
  (sign : Bool) (j : Fin E.m)
  (symbols : ∀ i l imaginary,
    ((symbolsW (p.node l) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
      reindex ((symbolsU l (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries)
    :
    (reindex).mapMatrix (formalOwningMatrix symbolsU sign j) = formalOwningMatrix symbolsW sign (p.node j) := by
  apply Matrix.ext
  intro row col
  exact (p.formalOwningTensorSeries_compare π base symbolsU symbolsW select eqs sign j symbols 0 1 (fun _ => col) row).symm

/-- An inverse in the original full formal ring is determined by the
retained Jacobian, even in the presence of fresh later bands. -/
theorem formalOwningInverse_compare
  (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
  (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
  (sign : Bool) (j : Fin E.m)
  (symbols : ∀ i l imaginary,
    ((symbolsW (p.node l) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
      reindex ((symbolsU l (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries)
    (inverseU : Matrix (Fin q) (Fin q) oldSeries)
    (inverseW : Matrix (Fin q) (Fin q) newSeries)
    (right : formalOwningMatrix symbolsU sign j * inverseU = 1)
    (left : inverseW * formalOwningMatrix symbolsW sign (p.node j) = 1) :
    (reindex).mapMatrix inverseU = inverseW := by
  have mapped := congrArg ((reindex).mapMatrix) right
  rw [map_mul,map_one,p.formalOwningMatrix_compare π base symbolsU symbolsW select eqs sign j symbols] at mapped
  calc
    (reindex).mapMatrix inverseU = 1 * (reindex).mapMatrix inverseU := (one_mul _).symm
    _ = (inverseW * formalOwningMatrix symbolsW sign (p.node j)) * (reindex).mapMatrix inverseU := by rw [left]
    _ = inverseW := by rw [mul_assoc,mapped,mul_one]

/-- The entire ambient correction polynomial compares across a retained
owning band once the two formal Jacobian inverses and owning symbols are known. -/
theorem formalOwningCorrectionSeries_compare
  (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
  (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
  (sign : Bool) (j : Fin E.m)
  (symbols : ∀ i l imaginary,
    ((symbolsW (p.node l) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
      reindex ((symbolsU l (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries)
    (inverseU : Matrix (Fin q) (Fin q) oldSeries)
    (inverseW : Matrix (Fin q) (Fin q) newSeries)
    (right : formalOwningMatrix symbolsU sign j * inverseU = 1)
    (left : inverseW * formalOwningMatrix symbolsW sign (p.node j) = 1)
    (a : ℝ) (i : Fin q) :
    formalOwningCorrectionSeries symbolsW sign (p.node j) inverseW a i =
      reindex (formalOwningCorrectionSeries symbolsU sign j inverseU a i) := by
  let US := fullOwningSeeds PU sign j
  let WS := fullOwningSeeds PW sign (p.node j)
  let ρ := tailScalarSeriesHom D.m (Fin.append D.b u)
  let v : OwningTaylorAtom q → newSeries := reindex ∘ formalOwningAtomSeries symbolsU sign j inverseU
  let w := formalOwningAtomSeries symbolsW sign (p.node j) inverseW
  have all (atom : OwningTaylorAtom q) : v atom = w atom := by
    cases atom with
    | tensor a h color row => exact (p.formalOwningTensorSeries_compare π base symbolsU symbolsW select eqs sign j symbols a h color row).symm
    | inverse row col =>
      exact congrArg (fun M : Matrix (Fin q) (Fin q) newSeries => M row col)
        (p.formalOwningInverse_compare π base symbolsU symbolsW select eqs sign j symbols inverseU inverseW right left)
  have oldOnly (r : ℝ) (inU : owningExponent r ∈ insert 0 US.support) (outW : owningExponent r ∉ insert 0 WS.support)
      (h : ℕ) (color : Fin h → Fin q) (row : Fin q) : v (.tensor r h color row) = 0 := by
    have pos : 0 < r := by
      rcases Set.mem_insert_iff.mp inU with zero | present
      · exact False.elim (outW (Or.inl zero))
      · exact ((fullOwningSeeds_mem PU sign j (owningExponent r)).mp present).1
    rw [all]
    exact formalOwningTensorSeries_absent symbolsW sign (p.node j) r pos (fun h => outW (Or.inr h)) h color row
  have newOnly (r : ℝ) (outU : owningExponent r ∉ insert 0 US.support) (inW : owningExponent r ∈ insert 0 WS.support)
      (h : ℕ) (color : Fin h → Fin q) (row : Fin q) : w (.tensor r h color row) = 0 := by
    have pos : 0 < r := by
      rcases Set.mem_insert_iff.mp inW with zero | present
      · exact False.elim (outU (Or.inl zero))
      · exact ((fullOwningSeeds_mem PW sign (p.node j) (owningExponent r)).mp present).1
    rw [← all]
    change reindex (formalOwningTensorSeries symbolsU sign j r h color row) = 0
    rw [formalOwningTensorSeries_absent symbolsU sign j r pos (fun h => outU (Or.inr h)),map_zero]
  have eq := owningCoefficientPolynomial_eval₂_compare (S := US) (T := WS) ρ v w
    (fun row col => all (.inverse row col)) (fun r _ _ h color row => all (.tensor r h color row))
    oldOnly newOnly (owningExponent a) i
  unfold formalOwningCorrectionSeries
  rw [MvPolynomial.map_eval₂Hom,p.independentReindex_scalarSeries π base]
  exact eq.symm

#print axioms independentReindex_scalarSeries
#print axioms formalOwningTensorSeries_compare
#print axioms formalOwningInverse_compare
#print axioms formalOwningCorrectionSeries_compare

end Hilbert16.CleanRoom.Retention
