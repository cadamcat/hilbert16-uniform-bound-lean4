import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogRegular
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Short logarithmic letters

Subarcs of bounded logarithmic clock length use the zero ordinary kernel: the
whole passage is a bounded analytic map of the endpoint arguments, computed by
the undamped mixed kernel of a large room of the logarithmic spec, which
needs no library.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

/-- The zero-displacement ordinary kernel on no arguments. -/
def zeroKernel : ScalarKernel 0 where
  kind := .ordinary
  role := Fin.elim0
  domain := univ
  domain_open := isOpen_univ
  marginCount := 0
  margin := Fin.elim0
  margin_analytic := fun j => Fin.elim0 j
  margin_positive := fun _ _ j => Fin.elim0 j
  positive_margin_complete := fun _ _ _ _ _ => trivial
  stateDomain := univ
  stateDomain_open := isOpen_univ
  field := fun _ => 0
  field_analytic := analyticOnNhd_const
  input := fun _ => 0
  input_analytic := analyticOnNhd_const
  solution := fun _ _ => 0
  solution_initial := fun _ _ => rfl
  solution_room := fun _ _ _ _ => trivial
  solution_derivative := fun _ _ t _ => hasDerivAt_const t 0
  transfer := fun _ => 0
  transfer_identity := fun _ _ => rfl
  transfer_analytic := analyticOnNhd_const

/-- The ordinary extension of the zero kernel. -/
def zeroExtension : OrdinaryKernelExtension zeroKernel where
  bounded := by
    have hset : (univ : Set (Space 0)) = {0} := by
      ext x
      simp only [mem_univ, mem_singleton_iff, true_iff]
      exact Subsingleton.elim x 0
    change Bornology.IsBounded (univ : Set (Space 0))
    rw [hset]
    exact Bornology.isBounded_singleton
  domain := univ
  domain_open := isOpen_univ
  closure_inside := subset_univ _
  extension := fun _ => 0
  analytic := analyticOnNhd_const
  identity := fun _ _ => rfl

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (C : LogChartAtlas P) (i j : Fin C.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec) (Lmax : ℝ)

/-- The admitted base of a short letter: admitted arguments of the large room
and bounded clock length. -/
def shortBase : Set (Space (logParamCount C (k := k) (r := r) + 4)) :=
  logBase i j D M1 ∩ {y | lLen i j y < Lmax}

theorem shortBase_open : IsOpen (shortBase C i j D M1 Lmax) := by
  have hc : ContinuousOn (lLen (C := C) (k := k) (r := r) i j) (logChartSet C i j) := fun y hy =>
    (lLen_analytic i j hy).continuousAt.continuousWithinAt
  have h := hc.isOpen_inter_preimage logChartSet_open (isOpen_Iio (a := Lmax))
  have : shortBase C i j D M1 Lmax = logBase i j D M1 ∩ (logChartSet C i j ∩
      lLen (C := C) (k := k) (r := r) i j ⁻¹' Iio Lmax) := by
    ext y
    simp only [shortBase, logBase, mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Iio]
    tauto
  rw [this]
  exact (logBase_open i j D M1).inter h

/-- The presentation of a short letter. -/
def shortPresentation :
    TerminalPresentation (logParamCount C (k := k) (r := r) + 4) 0 where
  kernel := zeroKernel
  arguments := explicitGraph (shortBase C i j D M1 Lmax) (shortBase_open C i j D M1 Lmax)
    (fun _ => (0 : Space 0)) (fun _ _ => analyticAt_const)
  argument_admissible := fun _ _ => trivial
  outputCoordinate := logMismatch C i j D M1
  output_analytic := fun y hy => (logPresentation C i j D M1).mismatch_analytic y hy.1
  physicalMismatch := logMismatch C i j D M1
  mismatch_analytic := fun y hy => (logPresentation C i j D M1).mismatch_analytic y hy.1
  tied_identity := fun _ _ => by
    show _ = _ - 0
    rw [sub_zero]

/-- A short letter, given its finite expression system. -/
def shortLetter (sys : TerminalLetterSystem (shortPresentation C i j D M1 Lmax))
    (ord : Space a → Space k) (A₀ : Space a → ℝ) (χ : Space a → Space r) : TerminalLetter where
  parameterCount := logParamCount C (k := k) (r := r)
  argumentCount := 0
  parameter := logLetterParam C ord A₀ χ
  presentation := shortPresentation C i j D M1 Lmax
  certificate := .ordinary zeroExtension
  expressionSystem := sys

/-- An actual subarc with admitted short ends is represented by the short
letter. -/
theorem short_terminal_subarc {ε : ℝ} (N : AnnulusForm P ε) (hm : N.statePower = 1)
    (hc : N.clockPower = 0)
    (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount) (M1 : MixedRoom D.spec)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (sys : TerminalLetterSystem (shortPresentation C i j D M1 Lmax))
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hκ : (D.κ : ℝ) * |signedAmp C N (A.parameter V)| = signedAmp C N (A.parameter V))
    (hκ' : (D.κ : ℝ) * signedAmp C N (A.parameter V) = |signedAmp C N (A.parameter V)|)
    (hbase : Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish)) ∈ shortBase C i j D M1 Lmax) :
    Nonempty (TerminalSubarc (shortLetter C i j D M1 Lmax sys N.factor.ordinary
      (signedAmp C N) (annulusChi N)) V curve start finish) := by
  apply terminal_subarc_of_vanishing P _ V curve start finish h hbase
  · intro γ α β hαβ hγ hreg hb
    exact log_mismatch_zero_on_path C i j N hm hc D M1 hDa hDβ hDF V h.degree hκ hκ' γ hαβ hγ
      hreg hb.1
  · exact log_right_regular C i j N D M1 V h.degree (curve start) (curve finish)
      (h.admissible finish (right_mem_Icc.mpr h.ordered.le)) hbase.1

#print axioms zeroExtension
#print axioms short_terminal_subarc

end Hilbert16.TerminalAnnuli
