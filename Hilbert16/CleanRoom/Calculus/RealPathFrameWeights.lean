import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Source-coordinate weights on the actual real ray -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The selected real free input has the same jets as the original real slice of
its complex path. The exponential free-path jet bound is uniform on the family at
all real points of an admitted angular room. Source: `02-flags.tex:288–336,366–407`,
`04-calculus.tex:46–77,588–605,856–869`. -/
theorem realSourceFreeJet_le (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool)
    (j : Fin m) (l : Fin k) (retained : j ≤ F.freeNode l)
    {u : ℝ} (inside : (u : ℂ) ∈ ((A.test i).geometry.room sign j).domain)
    {a : ℕ} (order : a ≤ R.jetOrder) :
    ‖realJet a (fun t => (packetRealSourcePath (A.test i) t (Fin.natAdd n l) : ℂ)) u‖ ≤
      Real.exp (A.commonBound * (A.test i).path.referenceLog (F.freeNode l) u) := by
  let T := A.test i
  have later : (T.geometry.room sign j).start < u := by
    simpa only [Complex.ofReal_re] using inside.1
  have start : T.path.start < u := T.geometry.path_start.trans_lt
    ((T.geometry.common_start sign j) ▸ later)
  have real : (fun t => (packetRealSourcePath T t (Fin.natAdd n l) : ℂ)) =ᶠ[𝓝 u]
      fun t => Complex.exp (T.path.freeLog (t : ℂ) l) := by
    filter_upwards [Ioi_mem_nhds start] with t past
    simp only [packetRealSourcePath, Fin.append_right]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im, Complex.exp_im, T.path.freeLog_real t past l, Real.sin_zero, mul_zero]
  have jets : realJet a (fun t => (packetRealSourcePath T t (Fin.natAdd n l) : ℂ)) u =
      realJet a (fun t => Complex.exp (T.path.freeLog (t : ℂ) l)) u := by
    simpa only [realJet, ← iteratedDeriv_eq_iterate] using real.iteratedDeriv_eq a
  change ‖realJet a (fun t => (packetRealSourcePath T t (Fin.natAdd n l) : ℂ)) u‖ ≤ _
  rw [jets]
  have fromGeometry := T.geometry.free_path_jets sign j l a (u : ℂ) retained
    ((order.trans (Nat.le_add_right R.jetOrder R.taylorOrder)).trans T.geometry_order) inside
  have bound : ‖realJet a (fun t => Complex.exp (T.path.freeLog (t : ℂ) l)) u‖ ≤
      Real.exp (T.geometry.constant * T.path.referenceLog (F.freeNode l) u) := by
    simpa only [Complex.ofReal_im, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re]
      using fromGeometry
  exact bound.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (A.geometry_bound i)
    ((zero_lt_one.trans (T.geometry.reference_positive sign j (F.freeNode l) u later)).le)))

/-- One common numerical cutoff orders the real logarithms of all members at the
queried columns. It uses only their pairwise rate gaps. Source: `04-calculus.tex:46–77,588–605`. -/
theorem referenceLog_antitone_at_commonFar (A : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, H.Ready (A.test i).path u →
      Antitone (fun l => (A.test i).path.referenceLog l u) := by
  let gap (i j : Fin m) : RateExpression m := .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))
  let row (i : Fin m) := (List.finRange m).filterMap fun j =>
    if i < j then some (gap i j, (0 : ℝ)) else none
  let H : RateThreshold m := ⟨(List.finRange m).flatMap row⟩
  refine ⟨H, ?_, ?_⟩
  · intro e mem
    obtain ⟨i, _, inRow⟩ := List.mem_flatMap.mp mem
    obtain ⟨j, _, he⟩ := List.mem_filterMap.mp inRow
    by_cases h : i < j
    · have eq : (gap i j, 0) = e := by simpa [h] using he
      subst e
      exact Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl⟩))
    · simp [h] at he
  intro i u ready l j order
  rcases lt_or_eq_of_le order with strict | rfl
  · have member : (gap l j, 0) ∈ H.comparisons :=
      List.mem_flatMap.mpr ⟨l, List.mem_finRange l,
        List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [strict]⟩⟩
    have compare := ready (gap l j, 0) member
    change 0 ≤ (A.test i).path.referenceLog l u + -1 * (A.test i).path.referenceLog j u at compare
    linarith
  · exact le_rfl

#print axioms realSourceFreeJet_le
#print axioms referenceLog_antitone_at_commonFar

end Hilbert16.CleanRoom
