import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BackgroundJetComparison
import Hilbert16.CleanRoom.Calculus.ProvisionalMarks
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BackgroundLowerOrder
/-! # The backgrounds of a served member

A native determination of the chart on a strip has background controls of every finite order. Lowered
to one fixed order they are compared with the controls of the reference member at the column where the
finite real jets agree. The path keeps the marks of its free nodes and gives up the others.
Source: `02-flags.tex:338–364,735–747`; `04-calculus.tex:46–57,695–709,795–812,927–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

theorem TrialBackground.mono {P : FreePath F} {D : BandDetermination P} {u M M' width : ℝ}
    (h : TrialBackground P D u M width) (le : M ≤ M') : TrialBackground P D u M' width :=
  ⟨h.domain, fun i w hw r r1 r2 => (h.jets i w hw r r1 r2).trans le, h.value, h.first⟩

/-- The constant of a control after its order is lowered on the inner half of a strip. -/
def loweredBound (J : ℕ) (M width : ℝ) : ℝ := ((J : ℝ) + 2) * M * (1 + width / 2) ^ (J + 1)

theorem loweredBound_mono {J : ℕ} {M M' width : ℝ} (positive : 0 < width) (le : M ≤ M') :
    loweredBound J M width ≤ loweredBound J M' width := by
  unfold loweredBound
  have : 0 < 1 + width / 2 := by positivity
  gcongr

theorem loweredBound_positive {J : ℕ} {M width : ℝ} (positive : 0 < width) (hM : 0 < M) :
    0 < loweredBound J M width := by
  unfold loweredBound; positivity

/-- A control on the inner half of a strip has a control of each lower order on the same set.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57`. -/
theorem ControlledBackground.lower {J : ℕ} (c : ControlledBackground J) {T : ℕ} (hT : T ≤ J) {width M : ℝ}
    (positive : 0 < width) (small : c.constant ≤ M) :
    ∃ c' : ControlledBackground T, c'.domain = c.domain ∩ {z : ℂ | |z.im| < width / 2} ∧
      c'.value = c.value ∧ c'.reference = c.reference ∧ c'.constant ≤ loweredBound J M width := by
  obtain ⟨c', d, v, r, e⟩ := ControlledBackground.exists_lowerOrder c T hT (width / 2) (half_pos positive)
  exact ⟨c', d, v, r, e.le.trans (loweredBound_mono positive small)⟩

/-- At a column where the real backgrounds have the same jets to the seventh order, the complex
backgrounds agree to the eighth order in the height, with one constant for the family.
Source: `02-flags.tex:735–747`; `04-calculus.tex:795–803,927–939`. -/
theorem controlledFamily_backgrounds_close (A : ControlledPacketTests F b R ι) (depth : 7 ≤ R.taylorOrder)
    {J : ℕ} (deep : 7 ≤ J) {M width : ℝ} (positive : 0 < width) {Q : FreePath F} {D : BandDetermination Q}
    (controls : Fin m → ControlledBackground J)
    (native : ∀ l, (controls l).domain = {z | |z.im| < width / 2} ∧
      (controls l).value = (fun z => D.background z l) ∧
      (controls l).reference = (fun t => (Q.referenceBackground t l : ℂ)) ∧ (controls l).constant ≤ M)
    (a : ι) {u : ℝ}
    (jets : ∀ l r, r ≤ 7 → realJet r (fun t => (Q.referenceBackground t l : ℂ)) u =
      realJet r (fun t => ((A.test a).path.referenceBackground t l : ℂ)) u)
    (sign : Bool) (band : Fin m) {x : ℂ} (column : x.re = u)
    (inside : x ∈ ((A.test a).geometry.room sign band).domain) (thin : |x.im| < width / 2) (l : Fin m) :
    ‖D.background x l - ((A.test a).geometry.determination sign band).background x l‖ ≤
      (loweredBound J M width + loweredBound R.taylorOrder A.commonBound width) * |x.im| ^ 8 := by
  obtain ⟨d1, v1, r1, c1⟩ := native l
  obtain ⟨B, bd, bv, br, bc⟩ := ControlledBackground.lower (controls l) deep positive c1
  obtain ⟨B', bd', bv', br', bc'⟩ := ControlledBackground.lower (A.backgroundControl a sign band l) depth positive
    (A.background_bound a sign band l)
  have inB : x ∈ B.domain := by rw [bd, d1]; exact ⟨thin, thin⟩
  have inB' : x ∈ B'.domain := by
    rw [bd']
    exact ⟨A.background_domain a sign band l ⟨inside, (A.test a).cut_le_re_of_mem_room inside⟩, thin⟩
  have ref : (A.backgroundControl a sign band l).reference =
      fun t => ((A.test a).path.referenceBackground t l : ℂ) := funext (A.background_reference a sign band l)
  have h := controlledBackground_difference_le B B' inB inB' (fun r hr => by
    rw [br, r1, br', ref, column]
    exact jets l r hr)
  rw [bv, v1, bv', A.background_value a sign band l inside] at h
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add bc bc') (by positivity))

/-- The path with the marks of its free nodes only. -/
def FreePath.freeMarked (P : FreePath F) : FreePath F :=
  FreePath.withMarks P (freeMarks P) (freeMarks_positive P)

theorem FreePath.freeMarked_tuned {P : FreePath F} (h : TunedFreeRules P) : TunedFreeRules (FreePath.freeMarked P) :=
  h.of_same_free rfl rfl (fun l => by
    change freeMarks P (F.freeNode l) = _
    simp [freeMarks]) (fun _ => rfl)

/-- A native path of the chart over the marked free path of a member runs over that member.
Source: `02-flags.tex:289–364`; `04-calculus.tex:46–57,695–709,795–812`. -/
theorem runsOver_of_native {old Q : FreePath F} {J N : ℕ} {M width : ℝ} (positive : 0 < width)
    (free : Q.freeLog = (FreePath.freeMarked old).freeLog) (start : Q.start = (FreePath.freeMarked old).start)
    (anchor : Q.anchor = (FreePath.freeMarked old).anchor)
    (mark : Q.uncappedAnchor = (FreePath.freeMarked old).uncappedAnchor)
    (real : ∀ l, Q.referenceLog (F.freeNode l) = (FreePath.freeMarked old).referenceLog (F.freeNode l))
    (controls : Fin m → ControlledBackground J) (order : N ≤ J + 1)
    (native : ∀ l, (controls l).domain = {z | |z.im| < width / 2} ∧
      (controls l).reference = (fun t => (Q.referenceBackground t l : ℂ)) ∧ (controls l).constant ≤ M)
    (bounded : ∀ t l, |Q.referenceBackground t l| ≤ M ∧ |deriv (fun u => Q.referenceBackground u l) t| ≤ M) :
    RunsOver old M N Q where
  free := free
  start := start
  anchor := anchor
  marks l := by
    rw [mark]
    change freeMarks old (F.freeNode l) = _
    simp [freeMarks]
  dependent i hi := by
    rw [mark]
    change freeMarks old i = none
    unfold freeMarks
    rw [if_neg hi]
  real := real
  value := bounded
  jets t i r _ hr := by
    obtain ⟨domain, reference, small⟩ := native i
    have h := ((controls i).real_jet_bound r (hr.trans order) t ⟨0, by
      rw [domain]
      change |((t : ℂ) + Complex.I * ((0 : ℝ) : ℂ)).im| < width / 2
      simpa using positive⟩).trans small
    rw [reference, congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) t, Complex.norm_real, Real.norm_eq_abs] at h
    exact h

#print axioms controlledFamily_backgrounds_close
#print axioms runsOver_of_native

end Hilbert16.CleanRoom
