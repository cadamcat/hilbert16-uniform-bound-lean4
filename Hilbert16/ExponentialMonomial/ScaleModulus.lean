import Hilbert16.PacketCalculus.BelowSideScale
/-!
# Uniform moduli of the later scales below a side

Past a start where the common geometry error is at most one, every later
current logarithm has real part within one of its reference logarithm; past
the gap comparisons the later reference logarithms are at most the own one;
and below the side the own reference logarithm is at most a fixed multiple of
the real part of the own scale. Hence every later scale has modulus at most
`exp (720 c Re Z_j + 1)`, uniformly on a controlled family. All three
conditions are comparisons of the family's own rate expressions.
Source: 03-separation.tex:93–100,115–118.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Filter

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A start past which a vanishing modulus is at most one. -/
theorem vanishingModulus_exists_le_one (e : VanishingModulus) : ∃ U : ℝ, ∀ u, U ≤ u → e.value u ≤ 1 := by
  have h := e.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨U, hU⟩ := eventually_atTop.mp h
  exact ⟨U, fun u hu => (hU u hu).le⟩

/-- A start of the family past which its common geometry error is at most one. -/
def errorStart {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) : ℝ :=
  Classical.choose (vanishingModulus_exists_le_one A.geometry_error)

theorem errorStart_spec {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (i : ι) {u : ℝ} (hu : errorStart A ≤ u) (hf : (A.test i).workingAnchor - R.backstep ≤ u) :
    (A.test i).geometry.error.value u ≤ 1 :=
  (A.geometry_error_bound i u hf).trans (Classical.choose_spec (vanishingModulus_exists_le_one A.geometry_error) u hu)

/-- The comparisons of the scale modulus: every logarithm past `exp` of the
error start, and every gap of reference logarithms nonnegative. -/
def scaleModulusThreshold {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) : RateThreshold m :=
  ⟨(List.finRange m).map (fun i => (RateExpression.logarithm i, Real.exp (errorStart A))) ++
    ((List.finRange m).flatMap fun i => (List.finRange m).filterMap fun l =>
      if i < l then some (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm l)), 0)
      else none)⟩

theorem scaleModulusThreshold_expressions {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) :
    ∀ e ∈ (scaleModulusThreshold A).comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons i
    exact ⟨t, ht, hte.symm⟩
  · obtain ⟨i, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨l, _, he⟩ := List.mem_filterMap.mp he
    by_cases hil : i < l
    · rw [if_pos hil] at he
      cases he
      obtain ⟨t, ht, hte⟩ := A.gap_comparisons i l hil
      exact ⟨t, ht, hte.symm⟩
    · rw [if_neg hil] at he
      cases he

/-- Readiness gives the error start at points on or after the backstep cut. -/
theorem scaleModulusThreshold_error {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hf : (A.test i).workingAnchor - R.backstep ≤ z.re)
    (hr : (scaleModulusThreshold A).Ready (A.test i).path z.re) :
    (A.test i).geometry.error.value z.re ≤ 1 := by
  have hstart : (A.test i).path.start < z.re := by
    have := hz.1
    rw [(A.test i).geometry.common_start] at this
    exact lt_of_le_of_lt (A.test i).geometry.path_start this
  have h := hr _ (List.mem_append_left _
    (List.mem_map.mpr ⟨(A.test i).path.smallestNode, List.mem_finRange _, rfl⟩))
  change Real.exp (errorStart A) ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode z.re at h
  rw [(A.test i).path.smallest_log z.re hstart, Real.exp_le_exp] at h
  exact errorStart_spec A i h hf

/-- Readiness orders the reference logarithms. -/
theorem scaleModulusThreshold_gap {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) {u : ℝ}
    (hr : (scaleModulusThreshold A).Ready (A.test i).path u) {j l : Fin m} (hjl : j ≤ l) :
    (A.test i).path.referenceLog l u ≤ (A.test i).path.referenceLog j u := by
  rcases hjl.lt_or_eq with hjl | rfl
  · have h := hr (.add (.logarithm j) (.mul (.constant (-1)) (.logarithm l)), 0)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
        List.mem_filterMap.mpr ⟨l, List.mem_finRange _, by rw [if_pos hjl]⟩⟩))
    change (0 : ℝ) ≤ (A.test i).path.referenceLog j u +
      (-1) * (A.test i).path.referenceLog l u at h
    linarith
  · exact le_rfl

/-- Every later scale has modulus at most `exp (ρ_j + 1)` on a ready point of
the room. -/
theorem scaleModulus_norm_le {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) {sign : Bool} {j l : Fin m} (hjl : j ≤ l) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hf : (A.test i).workingAnchor - R.backstep ≤ z.re)
    (hr : (scaleModulusThreshold A).Ready (A.test i).path z.re) :
    ‖((A.test i).geometry.determination sign j).scale l z‖ ≤
      Real.exp ((A.test i).path.referenceLog j z.re + 1) := by
  have herr := scaleModulusThreshold_error A i hz hf hr
  have hang := (A.test i).geometry.angular_real sign j l z hjl hz
  have hgap := scaleModulusThreshold_gap A i hr hjl
  unfold BandDetermination.scale
  rw [Complex.norm_exp, Real.exp_le_exp]
  have := (abs_le.mp (hang.trans herr)).2
  linarith

end Hilbert16.ExponentialMonomial
