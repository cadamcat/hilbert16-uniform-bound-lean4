import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.LowerEndFromFloor
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.BroadTaylorFit
import Hilbert16.CleanRoom.Calculus.TargetTrials
/-! # The equations of a square on the tubes around the branch

Over a tuned family of tests of the new chart, explicit from their working starts and slow on the whole forward range,
take all points of all usable bands, in each fibre all states within a fixed multiple of the Taylor error of the
branch, and every lower end before the point. These are complex targets of trials of the wide chart started at the
lower ends; the heights and the jets of the curves are at most one vanishing modulus, so the trials are slow after
every start. All equations of the square are read there at the determinations of the chart, with one bound and one
common threshold, a lead past a lower end where a threshold fixed with the family is ready.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,197–241,660–664,663–709,795–869,927–939`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

open private scalarTaylor_gap from Hilbert16.CleanRoom.Calculus.BroadTaylorFit

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The points of the angular rooms have small heights far out. Source: `02-flags.tex:288–295,352–364`. -/
theorem roomHeight_le {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {i : ι} {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    |z.im| ≤ A.commonBound ^ 2 * Real.exp (-z.re) := by
  let G := (A.test i).geometry
  let P := (A.test i).path
  let K := A.commonBound
  have K0 : 0 < K := A.commonBound_positive
  have c0 := G.constant_positive
  have cK : G.constant ≤ K := A.geometry_bound i
  have past := hz.1
  have cut : P.start < z.re := (A.test i).path_backstep.trans_lt ((A.test i).cut_lt_re_of_mem_room hz)
  have last : j ≤ P.smallestNode := by
    have := P.smallest_last
    rw [Fin.le_def]
    omega
  have slow : P.rate P.smallestNode z.re ≤ P.rate j z.re := by
    rcases last.eq_or_lt with h | h
    · rw [h]
    · exact (G.real_rate_order sign j j P.smallestNode z.re past h).le
  have clock := (G.real_rate_bounds sign j P.smallestNode z.re past).1
  rw [P.smallest_log z.re cut] at clock
  have rate : Real.exp z.re / K ≤ P.rate j z.re :=
    ((div_le_div_of_nonneg_left (Real.exp_pos _).le c0 cK).trans clock).trans slow
  have rate0 : 0 < P.rate j z.re := G.rates_positive sign j z.re past
  refine (G.angular_width sign j z hz).trans ?_
  rw [div_le_iff₀ rate0]
  have h : K * Real.exp (-z.re) * (Real.exp z.re) = K := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have paid := mul_le_mul_of_nonneg_left rate (show 0 ≤ K ^ 2 * Real.exp (-z.re) by positivity)
  calc
    G.constant ≤ K := cK
    _ = K ^ 2 * Real.exp (-z.re) * (Real.exp z.re / K) := by
      field_simp
      nlinarith
    _ ≤ _ := paid

/-- A column of a test at which its ordinary point is near the germ, the branch is defined, and the test runs on
the frame of the chart along the branch. Source: `04-calculus.tex:46–57,663–694,795–811`. -/
structure BranchColumn {S : CoreSquare P} (D : PacketCore Tag F (n + q) (Fin.append b u)) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) (N : Set (Space n)) {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (t : ℝ) : Prop where
  near : T.ordinary.real_reference t ∈ N
  source : packetRealSourcePath T t ∈ room.problem.sourceDomain
  frame : ∀ᶠ s in 𝓝 t, T.path.referenceBackground s =
    D.realBackgroundFunction (realOrdinaryGraphInput (packetRealSourcePath T s) (B.value (packetRealSourcePath T s)))

private theorem jet_abs (f : ℝ → ℝ) (e : ℕ) (t : ℝ) : ‖realJet e (fun s => (f s : ℂ)) t‖ = |iteratedDeriv e f t| := by
  rw [show realJet e (fun s => (f s : ℂ)) t = ((iteratedDeriv e f t : ℝ) : ℂ) from
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e f) t, Complex.norm_real, Real.norm_eq_abs]

end Hilbert16.CleanRoom
