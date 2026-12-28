import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.Retest.FormalArray
/-!
# Independent defects in the discarded free coordinates vanish

A prefix value of band `j` does not depend on the free coordinates of the nodes before `j`
(`additivePrefixValue_independent`), so neither do its independent jets, and its independent
defects in those coordinates are zero.
Source: `04-calculus.tex:90–100`; `06-additive.tex:1436–1450`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The raw function of a present label after the outer leading node is the prefix raw function. -/
private theorem earlyFreeDefect_raw_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α) :
    (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw
        sign ⟨j.castSucc, α⟩ =
      additivePrefixRaw hmodel X G word sign ⟨j.castSucc, α⟩ := by
  obtain ⟨h0, ha, -⟩ := hp
  have hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    apply h0
    have hv := congrArg Fin.val h
    simpa using hv
  have hnotlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro hlast
    have hv := congrArg Fin.val hlast
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    exact Nat.ne_of_lt j.isLt hv
  change additiveRaw X (additiveChartData G) word
      (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      (additivePrefixRaw hmodel X G word) sign ⟨j.castSucc, α⟩ = _
  unfold additiveRaw
  rw [ite_eq_right hroot, ite_eq_right ha, dite_eq_right hnotlast]

/-- Complex translations along one independent coordinate leave a function unchanged, and then
every complex independent jet of that function is unchanged too: the derivative of a function
that is invariant under a translation is invariant under the same translation. -/
private theorem earlyFreeDefect_jet_invariant {N : ℕ} (i : Fin N) (f : ComplexSpace N → ℂ)
    (hf : ∀ (x : ComplexSpace N) (c : ℂ), f (x + Pi.single i c) = f x) :
    ∀ (w : List (ComplexDerivativeSlot N)) (x : ComplexSpace N) (c : ℂ),
      complexIndependentJet w f (x + Pi.single i c) = complexIndependentJet w f x := by
  intro w
  induction w with
  | nil => exact hf
  | cons s w ih =>
    obtain ⟨p, b⟩ := s
    intro x c
    have hG : (fun y => complexIndependentJet w f (y + Pi.single i c)) =
        complexIndependentJet w f :=
      funext fun y => ih y c
    show fderiv ℝ (complexIndependentJet w f) (x + Pi.single i c)
        (Pi.single p (if b then Complex.I else 1)) =
      fderiv ℝ (complexIndependentJet w f) x (Pi.single p (if b then Complex.I else 1))
    rw [← fderiv_comp_add_right (Pi.single i c : ComplexSpace N), hG]

/-- A function that is unchanged by complex translations along one independent coordinate has
zero derivative in every direction of that coordinate, real or imaginary. -/
private theorem earlyFreeDefect_fderiv_free_eq_zero {N : ℕ} (i : Fin N) (G : ComplexSpace N → ℂ)
    (hG : ∀ (x : ComplexSpace N) (c : ℂ), G (x + Pi.single i c) = G x)
    (x : ComplexSpace N) (u : ℂ) : fderiv ℝ G x (Pi.single i u) = 0 := by
  by_cases hd : DifferentiableAt ℝ G x
  · have hline : ∀ t : ℝ, x + t • (Pi.single i u : ComplexSpace N) =
        x + Pi.single i ((t : ℂ) * u) := by
      intro t
      funext j
      by_cases hj : j = i
      · subst hj
        simp [Complex.real_smul]
      · simp [hj]
    have h0 : HasDerivAt (fun t : ℝ => t) 1 (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
    have hderiv : HasDerivAt (fun t : ℝ => x + t • (Pi.single i u : ComplexSpace N))
        (Pi.single i u : ComplexSpace N) 0 := by
      simpa using (h0.smul_const (Pi.single i u : ComplexSpace N)).const_add x
    have hcomp : HasDerivAt (fun t : ℝ => G (x + t • (Pi.single i u : ComplexSpace N)))
        (fderiv ℝ G x (Pi.single i u)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt hderiv (by simp)
    have hconst : (fun t : ℝ => G (x + t • (Pi.single i u : ComplexSpace N))) =
        fun _ => G x := by
      funext t
      rw [hline t]
      exact hG x ((t : ℂ) * u)
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (G x))
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- The independent defect of a post-lead prefix raw in a free coordinate of a node before the band
vanishes on the band room.

Proof sketch. The core's raw at the label is `additivePrefixRaw` (as `additivePrefixJet_raw_eq_prefixRaw`,
private in `Pending/PrefixSources.lean:28`, or `weightedRaw_eq`, `Pending/PrefixRoomGrowthWeighted.lean:19`:
unfold `additiveRaw` with the root, absent and terminal tests), which is the prefix value on the raw domain
after the lead (`additivePrefixRaw_eq_of_gt`). By `liftedEvaluation_jet_of_eq_local` (`PrefixValues.lean:2891`)
and the given domain membership, `(Ev.raw …).jet w' z = complexIndependentJet w' f (T.input z)` for every word `w'`,
with `f := additivePrefixValue hmodel X G word sign j.val j.isLt.le α`. By `additivePrefixValue_independent`
(`PrefixShifts.lean:3625`) `f (x + t • Pi.single (Fin.natAdd n q) 1) = f x` for all `x, t` (the ordinary part and
the free coordinates of the nodes `≥ j` are unchanged, `hq`); by induction on the word every
`complexIndependentJet w' f` has the same invariance (the `fderiv` of `f ∘ (· + v)` is that of `f` at the
translated point), so its real derivative in the direction `Pi.single (Fin.natAdd n q) _` vanishes (the
function is constant on that complex line: `HasFDerivAt` of a composition with the line). Both terms of
`liftedDefect … (.independent (Fin.natAdd n q))` are then zero.
Source: `04-calculus.tex:90–100`; `06-additive.tex:1436–1450`. -/
theorem additivePrefix_earlyFreeDefect_zero_on_domain (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α)
    (w : List (ComplexDerivativeSlot (n + k))) (q : Fin k) (hq : (F.freeNode q).val < j.val)
    {z : ℂ} (hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w (.independent (Fin.natAdd n q)) z = 0 := by
  have hgt : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (additiveOuterLeadNode hmodel G).val :=
    not_le.mpr hp.2.2
  have hraw := (earlyFreeDefect_raw_eq hmodel X G word hp).trans
    (additivePrefixRaw_eq_of_gt hmodel X G word sign ⟨j.castSucc, α⟩ hgt)
  obtain ⟨_, _, hjet⟩ := liftedEvaluation_jet_of_eq_local hraw (Ev.raw sign ⟨j.castSucc, α⟩) hz'
  have hbase : ∀ (x : ComplexSpace (n + k)) (c : ℂ),
      additivePrefixValue hmodel X G word sign j.val j.isLt.le α
          (x + Pi.single (Fin.natAdd n q) c) =
        additivePrefixValue hmodel X G word sign j.val j.isLt.le α x := by
    intro x c
    refine additivePrefixValue_independent hmodel X G word sign j.val j.isLt.le α
      (x + Pi.single (Fin.natAdd n q) c) x ?_ ?_
    · funext i
      have hne : Fin.castAdd k i ≠ Fin.natAdd n q := by
        intro h
        have hv := congrArg Fin.val h
        have hi := i.isLt
        simp at hv
        omega
      simp [complexOrdinaryPart, hne]
    · intro q' hq'
      have hne : q' ≠ q := by
        rintro rfl
        omega
      simp [complexFreePart, Fin.natAdd_inj, hne]
  have hinv := earlyFreeDefect_jet_invariant (Fin.natAdd n q)
    (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) hbase
  have hjetz : ∀ w' : List (ComplexDerivativeSlot (n + k)),
      (Ev.raw sign ⟨j.castSucc, α⟩).jet w' z =
        complexIndependentJet w' (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
          (T.input z) :=
    fun w' => hjet w'
  show (Ev.raw sign ⟨j.castSucc, α⟩).jet ((Fin.natAdd n q, true) :: w) z -
      Complex.I * (Ev.raw sign ⟨j.castSucc, α⟩).jet ((Fin.natAdd n q, false) :: w) z = 0
  rw [hjetz, hjetz]
  show fderiv ℝ (complexIndependentJet w
      (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)) (T.input z)
      (Pi.single (Fin.natAdd n q) Complex.I) -
    Complex.I * fderiv ℝ (complexIndependentJet w
      (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)) (T.input z)
      (Pi.single (Fin.natAdd n q) 1) = 0
  rw [earlyFreeDefect_fderiv_free_eq_zero (Fin.natAdd n q)
      (complexIndependentJet w (additivePrefixValue hmodel X G word sign j.val j.isLt.le α))
      (hinv w) (T.input z) Complex.I,
    earlyFreeDefect_fderiv_free_eq_zero (Fin.natAdd n q)
      (complexIndependentJet w (additivePrefixValue hmodel X G word sign j.val j.isLt.le α))
      (hinv w) (T.input z) 1]
  simp

/-- The early free-coordinate defect vanishes on the domain of a listed raw. -/
theorem additivePrefix_earlyFreeDefect_zero (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (_hα : (sign, ⟨j.castSucc, α⟩) ∈ R.labels)
    (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α)
    (w : List (ComplexDerivativeSlot (n + k))) (q : Fin k) (hq : (F.freeNode q).val < j.val)
    {z : ℂ} (hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w (.independent (Fin.natAdd n q)) z = 0 :=
  additivePrefix_earlyFreeDefect_zero_on_domain hmodel X G word Ev sign j α hp w q hq hz'

end Hilbert16.AdditiveA
