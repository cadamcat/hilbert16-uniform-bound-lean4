import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SeamExtension
import Hilbert16.Separation.SourceGeometry
/-!
Finite interpolation of the prescribed lateral logarithms on their actual
coupled domains. Ordered collars and their constant buffers retain local
pure-piece formulas at both edges, as in §3, lines 270–294 and 379–411.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- Successively interpolate the next value with its selected cutoff. -/
def successiveInterpolation (f χ : ℕ → ℂ) : ℕ → ℂ
  | 0 => f 0
  | q + 1 => (1 - χ q) * successiveInterpolation f χ q + χ q * f (q + 1)

private theorem successiveInterpolation_zero_tail (f χ : ℕ → ℂ) {j q : ℕ}
    (hjq : j ≤ q) (hzero : ∀ a, j ≤ a → a < q → χ a = 0) :
    successiveInterpolation f χ q = successiveInterpolation f χ j := by
  induction q with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ q ih =>
    by_cases hj : j = q + 1
    · subst j; rfl
    · have hle : j ≤ q := by omega
      rw [successiveInterpolation, hzero q hle (Nat.lt_succ_self q)]
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using
        ih hle (fun a hja haq => hzero a hja (haq.trans (Nat.lt_succ_self q)))

/-- A preceding cutoff equal to one and a zero tail select exactly the
prescribed pure value. -/
theorem successiveInterpolation_on_piece (f χ : ℕ → ℂ) {j q : ℕ}
    (hjq : j ≤ q) (hprevious : 0 < j → χ (j - 1) = 1)
    (hzero : ∀ a, j ≤ a → a < q → χ a = 0) :
    successiveInterpolation f χ q = f j := by
  rw [successiveInterpolation_zero_tail f χ hjq hzero]
  cases j with
  | zero => rfl
  | succ j =>
    have hχ : χ j = 1 := by simpa only [Nat.add_sub_cancel] using hprevious (by omega)
    simp only [successiveInterpolation, hχ, sub_self, zero_mul, one_mul, zero_add]

/-- When only one cutoff varies, the finite recursion is its actual
two-piece interpolation. -/
theorem successiveInterpolation_on_join (f χ : ℕ → ℂ) {j q : ℕ}
    (hjq : j < q) (hprevious : 0 < j → χ (j - 1) = 1)
    (hzero : ∀ a, j < a → a < q → χ a = 0) :
    successiveInterpolation f χ q = (1 - χ j) * f j + χ j * f (j + 1) := by
  rw [successiveInterpolation_zero_tail f χ (Nat.succ_le_of_lt hjq)
    (fun a hja haq => hzero a (by omega) haq), successiveInterpolation]
  rw [successiveInterpolation_on_piece f χ le_rfl hprevious (by omega)]

/-- Every earlier collar ends strictly before every later collar begins. -/
theorem collar_edges_separated {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j < l) :
    (geometry.room sign j).good u + (geometry.room sign j).collarWidth u <
      (geometry.room sign l).good u - (geometry.room sign l).collarWidth u := by
  let prev : Fin m := ⟨l.val - 1, by have := l.isLt; omega⟩
  have hprev : prev.val + 1 < m := by
    have := l.isLt
    change j.val < l.val at hjl
    dsimp only [prev]
    omega
  have hnext : (⟨prev.val + 1, hprev⟩ : Fin m) = l := by
    apply Fin.ext
    change j.val < l.val at hjl
    dsimp only [prev]
    omega
  have hnest := geometry.contours_nested sign prev hprev u hu
  rw [hnext] at hnest
  have hs : (geometry.room sign j).start < u := by rwa [geometry.common_start]
  have hp : (geometry.room sign prev).start < u := by rwa [geometry.common_start]
  have horder := ((geometry.room sign j).ordered u hs).2.1
  have hside := (geometry.room sign j).side_positive u hs
  have hprevside := (geometry.room sign prev).side_positive u hp
  have hle : j ≤ prev := by change j.val ≤ l.val - 1; change j.val < l.val at hjl; omega
  have hmono := (side_height_strictMono geometry sign hu).monotone hle
  linarith

private theorem collar_lower_monotone {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u - (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u - (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign j).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign j).collar_positive u hs
    linarith

private theorem collar_upper_monotone {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u + (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u + (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign l).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign l).collar_positive u hs
    linarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private noncomputable def logarithmSequence {a c : ℕ} {S : FlagSignature a c} {P : FreePath S}
    (geometry : AngularGeometry P) (sign : Bool) (l : Fin a) (z : ℂ) (q : ℕ) : ℂ :=
  if h : q < a then (geometry.determination sign ⟨q, h⟩).logarithm l z else 0

private noncomputable def joinSequence (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (z : ℂ) (q : ℕ) : ℂ :=
  if h : q < p.val then extendedJoinCutoff G i sign ⟨q, h.trans p.isLt⟩ h z else 0

/-- The actual lateral raw logarithm, interpolated successively through all
selected inner collars, with the prescribed logarithm at each piece. -/
noncomputable def rawLateralLog (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (l : Fin m) (z : ℂ) : ℂ :=
  successiveInterpolation (logarithmSequence (A.test i).geometry sign l z)
    (joinSequence G i sign z) p.val

private theorem joinSequence_on_closed_piece (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ coupledClosedInterior (A.test i).geometry sign j p) (q : Fin p.val) :
    (fun w => joinSequence G i sign w q.val) =ᶠ[𝓝 z]
      (fun _ => if q.val < j.val then 1 else 0) := by
  let s : Fin m := ⟨q.val, q.isLt.trans p.isLt⟩
  have hsp : s < p := q.isLt
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1.1
  have hs : ((A.test i).geometry.room sign s).start < z.re := by
    rwa [(A.test i).geometry.common_start]
  have hw := ((A.test i).geometry.room sign s).collar_positive z.re hs
  by_cases hqj : q.val < j.val
  · have hjpos : 0 < j.val := by omega
    let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hspre : s ≤ prev := by change q.val ≤ j.val - 1; omega
    have hmono := collar_upper_monotone (A.test i).geometry sign hstart hspre
    have hbound := hz.2.1 hjpos
    have hbuffer : ((A.test i).geometry.room sign s).good z.re +
        ((A.test i).geometry.room sign s).collarWidth z.re / 2 < signedHeight sign z := by
      change ((A.test i).geometry.room sign prev).good z.re +
        ((A.test i).geometry.room sign prev).collarWidth z.re ≤ signedHeight sign z at hbound
      linarith
    simpa only [joinSequence, dite_eq_left q.isLt, ite_eq_left hqj, s] using
      extendedJoinCutoff_eventuallyEq_one G hsp hstart hbuffer
  · have hjs : j ≤ s := le_of_not_gt hqj
    have hjp' : j < p := hjs.trans_lt hsp
    have hmono := collar_lower_monotone (A.test i).geometry sign hstart hjs
    have hbound := hz.2.2 hjp'
    have hbuffer : signedHeight sign z < ((A.test i).geometry.room sign s).good z.re -
        ((A.test i).geometry.room sign s).collarWidth z.re / 2 := by linarith
    simpa only [joinSequence, dite_eq_left q.isLt, ite_eq_right hqj, s] using
      extendedJoinCutoff_eventuallyEq_zero G hsp hstart hbuffer

/-- On a closed pure piece the raw logarithm retains the actual original
germ, including both endpoints of adjacent collars. -/
theorem rawLateralLog_eventuallyEq_on_closed_piece (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hjp : j ≤ p)
    (hz : z ∈ coupledClosedInterior (A.test i).geometry sign j p) (l : Fin m) :
    rawLateralLog G i sign l =ᶠ[𝓝 z] ((A.test i).geometry.determination sign j).logarithm l := by
  have hprofiles := eventually_all.mpr (joinSequence_on_closed_piece G hz)
  filter_upwards [hprofiles] with w hw
  have hprevious : 0 < j.val → joinSequence G i sign w (j.val - 1) = 1 := by
    intro hjpos
    have hp : j.val - 1 < p.val := by change j.val ≤ p.val at hjp; omega
    simpa only [ite_eq_left (show j.val - 1 < j.val by omega)] using hw ⟨j.val - 1, hp⟩
  have hzero : ∀ a, j.val ≤ a → a < p.val → joinSequence G i sign w a = 0 := by
    intro a hja hap
    simpa only [ite_eq_right (not_lt.mpr hja)] using hw ⟨a, hap⟩
  have h := successiveInterpolation_on_piece
    (logarithmSequence (A.test i).geometry sign l w) (joinSequence G i sign w)
    hjp hprevious hzero
  simpa only [rawLateralLog, logarithmSequence, dite_eq_left j.isLt] using h

private theorem joinSequence_on_collar (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hj : j < p)
    (hz : z ∈ ((A.test i).geometry.room sign j).collar) (q : Fin p.val) :
    (fun w => joinSequence G i sign w q.val) =ᶠ[𝓝 z]
      (fun w => if q.val < j.val then 1 else if q.val = j.val then
        ((G.packet i sign).joinRule j hj).value w else 0) := by
  let s : Fin m := ⟨q.val, q.isLt.trans p.isLt⟩
  have hsp : s < p := q.isLt
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1.1
  have hs : ((A.test i).geometry.room sign s).start < z.re := by
    rwa [(A.test i).geometry.common_start]
  have hw := ((A.test i).geometry.room sign s).collar_positive z.re hs
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  by_cases hqj : q.val < j.val
  · have hsep := collar_edges_separated (A.test i).geometry sign hstart (show s < j from hqj)
    have hbuffer : ((A.test i).geometry.room sign s).good z.re +
        ((A.test i).geometry.room sign s).collarWidth z.re / 2 < signedHeight sign z := by linarith
    simpa only [joinSequence, dite_eq_left q.isLt, ite_eq_left hqj, s] using
      extendedJoinCutoff_eventuallyEq_one G hsp hstart hbuffer
  · by_cases heq : q.val = j.val
    · have hindex : (⟨q.val, q.isLt.trans p.isLt⟩ : Fin m) = j := Fin.ext heq
      simpa only [joinSequence, dite_eq_left q.isLt, ite_eq_right hqj,
        ite_eq_left heq, hindex] using extendedJoinCutoff_eventuallyEq_on_collar G hj hz
    · have hjs : j < s := by change j.val < q.val; omega
      have hsep := collar_edges_separated (A.test i).geometry sign hstart hjs
      have hbuffer : signedHeight sign z < ((A.test i).geometry.room sign s).good z.re -
          ((A.test i).geometry.room sign s).collarWidth z.re / 2 := by linarith
      simpa only [joinSequence, dite_eq_left q.isLt, ite_eq_right hqj,
        ite_eq_right heq, s] using extendedJoinCutoff_eventuallyEq_zero G hsp hstart hbuffer

/-- On an open collar the raw logarithm retains the entire prescribed
two-piece interpolation germ. -/
theorem rawLateralLog_eventuallyEq_on_collar (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hj : j < p)
    (hz : z ∈ ((A.test i).geometry.room sign j).collar) (l : Fin m) :
    rawLateralLog G i sign l =ᶠ[𝓝 z] (fun w =>
      (1 - ((G.packet i sign).joinRule j hj).value w) *
        ((A.test i).geometry.determination sign j).logarithm l w +
      ((G.packet i sign).joinRule j hj).value w *
        ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm l w) := by
  have hprofiles := eventually_all.mpr (joinSequence_on_collar G hj hz)
  filter_upwards [hprofiles] with w hw
  have hprevious : 0 < j.val → joinSequence G i sign w (j.val - 1) = 1 := by
    intro hjpos
    have hp : j.val - 1 < p.val := by change j.val < p.val at hj; omega
    simpa only [ite_eq_left (show j.val - 1 < j.val by omega)] using hw ⟨j.val - 1, hp⟩
  have hzero : ∀ a, j.val < a → a < p.val → joinSequence G i sign w a = 0 := by
    intro a hja hap
    simpa only [ite_eq_right (not_lt.mpr hja.le), ite_eq_right (ne_of_gt hja)] using hw ⟨a, hap⟩
  have hχ : joinSequence G i sign w j.val = ((G.packet i sign).joinRule j hj).value w := by
    simpa only [lt_self_iff_false, ite_false, ite_eq_left rfl, ite_true] using hw ⟨j.val, hj⟩
  have h := successiveInterpolation_on_join
    (logarithmSequence (A.test i).geometry sign l w) (joinSequence G i sign w)
    hj hprevious hzero
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  simpa only [rawLateralLog, hχ, logarithmSequence, dite_eq_left j.isLt, dite_eq_left hjnext] using h

/-- Every actual lateral raw logarithm is smooth throughout the coupled
domain, including its pure-piece collar endpoints. -/
theorem contDiffOn_rawLateralLog (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (l : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (rawLateralLog G i sign l)
      (coupledDomain (A.test i).geometry sign p) := by
  intro z hz
  rcases (G.packet i sign).cover z hz with ⟨j, hj, hpiece⟩ | ⟨j, hj, hcollar⟩
  · have hdom := (A.test i).geometry.domain_inside sign j hpiece.1
    have hlog := (((A.test i).geometry.determination sign j).logarithm_smooth l).contDiffAt
      (((A.test i).geometry.determination sign j).domain_open.mem_nhds hdom)
    exact ((hlog.of_le (by simp)).congr_of_eventuallyEq
      (rawLateralLog_eventuallyEq_on_closed_piece G hj hpiece l)).contDiffWithinAt
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have ha := (((A.test i).geometry.determination sign j).logarithm_smooth l).contDiffAt
      (((A.test i).geometry.determination sign j).domain_open.mem_nhds
        ((A.test i).geometry.domain_inside sign j hcollar.1))
    have hb := (((A.test i).geometry.determination sign next).logarithm_smooth l).contDiffAt
      (((A.test i).geometry.determination sign next).domain_open.mem_nhds
        ((A.test i).geometry.domain_inside sign next hnext))
    have hχ := ((G.packet i sign).joinRule j hj).smooth.contDiffAt
      ((inner_collar_isOpen (A.test i).geometry sign j hjnext).mem_nhds hcollar)
    have hmodel : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (1 - ((G.packet i sign).joinRule j hj).value w) *
        ((A.test i).geometry.determination sign j).logarithm l w +
        ((G.packet i sign).joinRule j hj).value w *
          ((A.test i).geometry.determination sign next).logarithm l w) z :=
      ((contDiffAt_const.sub hχ).mul (ha.of_le (by simp))).add (hχ.mul (hb.of_le (by simp)))
    exact (hmodel.congr_of_eventuallyEq
      (rawLateralLog_eventuallyEq_on_collar G hj hcollar l)).contDiffWithinAt

/-- On a closed pure piece the actual raw logarithm's derivative defect is
the defect of its own prescribed determination. -/
theorem pathDefect_rawLateralLog_on_closed_piece (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hjp : j ≤ p)
    (hz : z ∈ coupledClosedInterior (A.test i).geometry sign j p) (l : Fin m) :
    pathDefect (rawLateralLog G i sign l) z =
      pathDefect (((A.test i).geometry.determination sign j).logarithm l) z :=
  pathDefect_congr (rawLateralLog_eventuallyEq_on_closed_piece G hjp hz l)

/-- Differentiation on a selected collar retains its exact cutoff term and
both original logarithm defects. -/
theorem pathDefect_rawLateralLog_on_collar (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hj : j < p)
    (hz : z ∈ ((A.test i).geometry.room sign j).collar) (l : Fin m) :
    pathDefect (rawLateralLog G i sign l) z =
      (1 - ((G.packet i sign).joinRule j hj).value z) *
        pathDefect (((A.test i).geometry.determination sign j).logarithm l) z +
      ((G.packet i sign).joinRule j hj).value z *
        pathDefect (((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm l) z +
      (((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm l z -
        ((A.test i).geometry.determination sign j).logarithm l z) *
          pathDefect ((G.packet i sign).joinRule j hj).value z := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  have hnext := (collar_inward_next (A.test i).geometry hjnext hz).1
  have hχ := ((G.packet i sign).joinRule j hj).smooth.contDiffAt
    ((inner_collar_isOpen (A.test i).geometry sign j hjnext).mem_nhds hz)
  rw [pathDefect_congr (rawLateralLog_eventuallyEq_on_collar G hj hz l)]
  exact pathDefect_interpolation (hχ.differentiableAt (by simp))
    (band_logarithm_differentiableAt (A.test i).geometry hz.1 l)
    (band_logarithm_differentiableAt (A.test i).geometry hnext l)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.collar_edges_separated
#print axioms Hilbert16.Separation.rawLateralLog_eventuallyEq_on_closed_piece
#print axioms Hilbert16.Separation.rawLateralLog_eventuallyEq_on_collar
#print axioms Hilbert16.Separation.contDiffOn_rawLateralLog
#print axioms Hilbert16.Separation.pathDefect_rawLateralLog_on_closed_piece
#print axioms Hilbert16.Separation.pathDefect_rawLateralLog_on_collar
