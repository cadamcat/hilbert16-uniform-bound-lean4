import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.Jump
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorBounds
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialResiduals
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.HistoryComparison
import Hilbert16.CleanRoom.Calculus.OldBandRead
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.DifferentialClearing.TaylorResidual
import Hilbert16.ImplicitRoots.ComplexTubeRoots
import Hilbert16.LocalElimination.TestLaws
/-! # The piecewise residual of the original comparisons -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The selected intervals join the real anchor to the current band.
Source: `04-calculus.tex:856–889`. -/
def residualBand {m : ℕ} (band : Fin m) (a : Fin (band.val + 1)) : Fin m :=
  ⟨a.val, a.isLt.trans_le (Nat.succ_le_of_lt band.isLt)⟩

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}
  {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}
  {indices : Fin q → Fin (d + 1)} {problem : RealRegularImplicitProblem (n + k) q}
  {branch : RealOrdinaryBranch problem}
  {R : PacketRequest m n k b} {test : PacketTest F n b R}
  {oldDemand : Fin q → PacketRequest m (n + q) k (Fin.append b u)}
  {previousOrder broadOrder N : ℕ} {broadConstant : ℝ} {sign : Bool} {band : Fin m} {z : ℂ}
  {raw : Fin q → LiftedFunction Tag ((n + q) + k)}
  {V : HistoryComparison problem branch test oldDemand
    previousOrder broadOrder N broadConstant sign band z raw}

/-- On every interval the residual is the actual old raw along the
unchanged composite Taylor candidate. The selected test keeps the same
free path at every such evaluation, including both sides of each join.
Source: `04-calculus.tex:839–889`. -/
structure HistoryResidual (V : HistoryComparison problem branch test oldDemand
    previousOrder broadOrder N broadConstant sign band z raw) where
  piecewise : PiecewiseTrialResidual V.trial band.val
  current : (piecewise.current (test.input z)).val = band.val

/-- The actual old evaluations on the two sides of each vertical join.
Source: `04-calculus.tex:856–889`. -/
def HistoryResidual.OldReads (W : HistoryResidual V) (H : StageHistory origin Y B)
    (indices : Fin q → Fin (d + 1)) :=
  ∀ (a : Fin (band.val + 1)) t,
    t ∈ Icc ((W.piecewise.pieces (test.input z)).cut a.val)
      ((W.piecewise.pieces (test.input z)).cut (a.val + 1)) →
    ∀ i, OldBandRead (H.laws (indices i)) (oldDemand i) sign (residualBand band a) 0
      (atHeight sign z.re t) (ordinaryGraphInput (test.input (atHeight sign z.re t))
        (branchTaylor branch.value test (N - 1) (atHeight sign z.re t)))

/-- The residual trace retains its own free path, original raw values
and endpoint determinations. Source: `04-calculus.tex:856–889`. -/
def HistoryResidual.KeepsReadings (W : HistoryResidual V) (marks : Fin m → Tag)
    (old : W.OldReads H indices) : Prop :=
  (∀ a t ht i, (old a t ht i).mark = marks (residualBand band a)) ∧
  (∀ a t ht i, ((old a t ht i).state.family.test ()).path.freeLog = test.path.freeLog) ∧
  (∀ a t ht i, (W.piecewise.pieces (test.input z)).residual a t i = (old a t ht i).jet []) ∧
  (∀ (ht : 0 ∈ Icc ((W.piecewise.pieces (test.input z)).cut 0)
      ((W.piecewise.pieces (test.input z)).cut 1)) i,
    (old 0 0 ht i).mark = (Y 0).core.realLift (realOrdinaryGraphInput
      (packetRealSourcePath test z.re) (branch.value (packetRealSourcePath test z.re)))) ∧
  ∀ (ht : |z.im| ∈ Icc
      ((W.piecewise.pieces (test.input z)).cut (W.piecewise.current (test.input z)).val)
      ((W.piecewise.pieces (test.input z)).cut ((W.piecewise.current (test.input z)).val + 1))) i,
    (old (W.piecewise.current (test.input z)) |z.im| ht i).mark = V.chart.lift

/-- The selected vertical joins are on the actual angular collars.
Their one-sided residual derivatives retain exponential accuracy in
the original scales. Source: `04-calculus.tex:856–889`. -/
def HistoryResidual.ExponentiallySmallSeams (W : HistoryResidual V) (constant precision : ℝ) : Prop :=
  ∀ seam : Fin band.val,
    let j := residualBand band seam.castSucc
    let pieces := W.piecewise.pieces (test.input z)
    let point := atHeight sign z.re (pieces.cut (seam.val + 1))
    point ∈ (test.geometry.room sign j).collar ∧
    ∀ a, a < N → ‖pieces.jump seam a‖ ≤
      constant * Real.exp (-precision * ((test.geometry.determination sign j).scale j point).re)

/-- Integrating the actual vertical pieces pays the numerical residual
bound on the same Taylor candidate used in contraction.
Source: `04-calculus.tex:856–912`. -/
def historyResidualBound (W : HistoryResidual V) : ComplexTrialResidualBound V.trial where
  constant := W.piecewise.derivativeConstant / (N.factorial : ℝ) +
    (band.val * N : ℕ) * W.piecewise.seamConstant
  constant_nonnegative := add_nonneg
    (div_nonneg W.piecewise.derivative_nonnegative (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) W.piecewise.seam_nonnegative)
  bound := by
    intro y hy
    rw [W.piecewise.actual_residual y hy]
    have power := (Packages.piecewise_taylor_residual_proof (W.piecewise.pieces y)).power_bound
      W.piecewise.seamConstant W.piecewise.seam_nonnegative (W.piecewise.seam_bound y hy)
      (W.piecewise.current y) |V.trial.height y| (W.piecewise.sample_room y hy)
    apply power.trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
    exact add_le_add (div_le_div_of_nonneg_right (W.piecewise.derivative_bound y hy)
      (Nat.cast_nonneg N.factorial)) le_rfl
  radius_fits := W.piecewise.radius_fits

/-- Contract on the original comparison tube using its paid residual.
Source: `04-calculus.tex:894–912`. -/
theorem HistoryResidual.roots (W : HistoryResidual V) : Nonempty (ComplexTubeRoot V.trial) :=
  Packages.complex_comparison_tube_roots_proof V.equation V.trial (historyResidualBound W)

#print axioms historyResidualBound
#print axioms HistoryResidual.roots

end Hilbert16.CleanRoom
