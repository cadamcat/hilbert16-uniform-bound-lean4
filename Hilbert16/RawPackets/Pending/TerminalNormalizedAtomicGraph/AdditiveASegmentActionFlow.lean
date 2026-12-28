import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionIndependent
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionPhysicalField
/-! # Actual additive subinterval trajectories in independent action coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem actionPhysicalProfiles_slow (L : SlowProfileList) (χ : Space L.count) (lo T w : ℝ) :
    actionPhysicalProfiles (fun j => (L.exponent j : ℝ)) χ lo T w =
      slowProfiles L lo (lo + T) w χ := by
  ext j
  have hne : (L.exponent j : ℝ) ≠ 0 := by exact_mod_cast L.nonzero j
  simp only [actionPhysicalProfiles, slowProfiles]
  by_cases hn : L.exponent j < 0
  · have hn' : (L.exponent j : ℝ) ≤ 0 := by exact_mod_cast hn.le
    simp only [if_pos hn, if_pos hn', Real.rpow_eq_pow]
  · have hn' : ¬ (L.exponent j : ℝ) ≤ 0 := by
      have hnonneg : (0 : ℝ) ≤ (L.exponent j : ℝ) := by exact_mod_cast le_of_not_gt hn
      exact not_le.mpr (lt_of_le_of_ne hnonneg (Ne.symm hne))
    simp only [if_neg hn, if_neg hn', Real.rpow_eq_pow]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveASegmentActionAmplitudes (lo hi : ℝ) (x : Space a) : Space S.slow.count :=
  additiveReanchoredSlow S.slow (C.layout x).1 (C.layout x).2.1 lo
    (lo + additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1 lo hi) (C.layout x).2.2.2.1

def additiveASegmentActionParameters (lo hi : ℝ) (x : Space a) :
    Space (S.ordinaryDimension + S.slow.count + 3) :=
  actionParameter (C.layout x).2.2.2.2.2 (additiveASegmentActionAmplitudes C lo hi x)
    ((C.layout x).2.2.1 * (C.layout x).1 / lo)
    (additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1 lo hi / lo)
    (additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1 lo hi)

def additiveASegmentActionState (lo hi : ℝ) (x : Space a) (s : ℝ) : ℝ :=
  additiveAPhysicalState C x (additiveASegmentActionPoint S (C.layout x).1 (C.layout x).2.2.1 lo hi s)

/-- Both signs of every slow power reanchor exactly on the whole physical
subinterval; no endpoint matching equation is supplied as a premise. -/
theorem additiveASegmentActionProfiles_original {x : Space a} (hx : x ∈ K.domain)
    (lo hi : ℝ) (hqlo : (C.layout x).1 ≤ lo) (hlohi : lo < hi)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    actionPhysicalProfiles (fun j => (S.slow.exponent j : ℝ))
      (additiveASegmentActionAmplitudes C lo hi x) lo
      (additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1 lo hi)
      (additiveASegmentActionPoint S (C.layout x).1 (C.layout x).2.2.1 lo hi s) =
    slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
      (additiveASegmentActionPoint S (C.layout x).1 (C.layout x).2.2.1 lo hi s)
      (C.layout x).2.2.2.1 := by
  have h := additiveAAction_admitted C hx
  have hd := additiveASegmentAction_data _ _ lo hi h.1 h.2.1 hqlo hlohi
  have hp := additiveASegmentActionPoint_mem S _ _ lo hi h.1 h.2.1 hqlo hlohi hs
  have hQ : 0 < (C.layout x).2.1 := by
    have hh : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx).2.1
    linarith only [hh, h.1]
  rw [actionPhysicalProfiles_slow]
  exact additiveReanchoredSlow_identity S.slow _ _ _ _ _ _ h.1 hQ hd.1
    (add_pos hd.1 hd.2.2) (hd.1.trans_le hp.1)

theorem additiveASegmentActionProfiles_normalized {x : Space a} (hx : x ∈ K.domain)
    (lo hi : ℝ) (hqlo : (C.layout x).1 ≤ lo) (hlohi : lo < hi)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveASegmentActionParameters C lo hi x, s, fun _ => z) =
    slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
      (additiveASegmentActionPoint S (C.layout x).1 (C.layout x).2.2.1 lo hi s)
      (C.layout x).2.2.2.1 := by
  have h := additiveAAction_admitted C hx
  have hd := additiveASegmentAction_data _ _ lo hi h.1 h.2.1 hqlo hlohi
  have he := actionProfiles_physical (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
    (C.layout x).2.2.2.2.2 (additiveASegmentActionAmplitudes C lo hi x) lo
    ((C.layout x).2.2.1 * (C.layout x).1)
    (additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1 lo hi) s z hd.1 hd.2.2.le
  exact he.trans (additiveASegmentActionProfiles_original C hx lo hi hqlo hlohi hs)

/-- Restricting the actual old solution and changing its action clock
gives the full independent normalized field in both damped orientations.
The damping length and ratio stay in separate independent slots.
Source: 10-terminal.tex:333–347,890–945; 11-counting.tex:724–778. -/
theorem additiveASegmentActionState_derivative {x : Space a} (hx : x ∈ K.domain)
    (lo hi : ℝ) (hqlo : (C.layout x).1 ≤ lo) (hlohi : lo < hi)
    (hhip : hi ≤ C.outerEndpoint x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (additiveASegmentActionState C lo hi x)
      (additiveAActionIndependentField S
        (additiveASegmentActionParameters C lo hi x, s, fun _ => additiveASegmentActionState C lo hi x s) 0) s := by
  have h := additiveAAction_admitted C hx
  have hd := additiveASegmentAction_data _ _ lo hi h.1 h.2.1 hqlo hlohi
  have hp := additiveASegmentActionPoint_mem S _ _ lo hi h.1 h.2.1 hqlo hlohi hs
  have hw := And.intro (hqlo.trans hp.1) (hp.2.trans hhip)
  have hder := (additiveAPhysicalState_derivative C hx hw).comp s
    (hasDerivAt_actionPhysicalClock lo ((C.layout x).2.2.1 * (C.layout x).1)
      (additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1 lo hi)
      (additiveAActionReverse S) s hd.1 hd.2.2.le hd.2.1 hs)
  have hf := actionNormalizedField_physical S.sign (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (additiveAActionRemainder S)
    (C.layout x).2.2.2.2.2 (additiveASegmentActionAmplitudes C lo hi x) lo
    ((C.layout x).2.2.1 * (C.layout x).1)
    (additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1 lo hi) s
    (additiveASegmentActionState C lo hi x s) hd.1 hd.2.2.le hd.2.1 hs
  have hprofiles := additiveASegmentActionProfiles_original C hx lo hi hqlo hlohi hs
  dsimp only [additiveASegmentActionPoint] at hprofiles
  rw [hprofiles] at hf
  exact hder.congr_deriv hf

theorem additiveASegmentActionState_endpoints {x : Space a} (hx : x ∈ K.domain)
    (lo hi : ℝ) (hqlo : (C.layout x).1 ≤ lo) (hlohi : lo < hi) :
    additiveASegmentActionState C lo hi x 0 =
        additiveAPhysicalState C x (if S.sign = -1 then lo else hi) ∧
      additiveASegmentActionState C lo hi x 1 =
        additiveAPhysicalState C x (if S.sign = -1 then hi else lo) := by
  have h := additiveAAction_admitted C hx
  have he := additiveASegmentActionPoint_endpoints S _ _ lo hi h.1 h.2.1 hqlo hlohi
  exact ⟨congrArg (additiveAPhysicalState C x) he.1, congrArg (additiveAPhysicalState C x) he.2⟩

end Hilbert16.RawPackets
