import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixRep
import Hilbert16.BoxKernels.SimpleZero.MixedPath
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
/-!
# Finite families of damped mixed rooms with libraries

For an orientation `κ`, the closure of the realized ordinary blocks is
compact. Every point of it carries the damped mixed spec centred there, a
room below the spec's fixed library room and its library; finitely many of
the parameter balls of these rooms cover the realized ordinary blocks.
Source: 10-terminal.tex:220–252; 08-mixed.tex:209–343.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The realized ordinary blocks. -/
def physOrd (Fm : SimpleZeroForm N) : Set (Space N.factor.ordinaryCount) :=
  {ω | ∃ x ∈ Fm.supp, ω = N.factor.ordinary (fun i => x (Fin.castAdd 2 i))}

theorem physOrd_closure_compact (Fm : SimpleZeroForm N) :
    IsCompact (closure (physOrd Fm)) := by
  obtain ⟨K, hK, -, hphys⟩ := Fm.phys_dom
  have hc : Continuous (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      argOrd w) := continuous_pi fun i => continuous_apply _
  have hKω : IsCompact ((fun w => argOrd w) '' K) := hK.image hc
  refine hKω.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ hKω.isClosed
  rintro ω ⟨x, hx, rfl⟩
  exact ⟨_, hphys x hx, argOrd_boxArg _ _⟩

/-- A finite family of damped rooms with libraries covering the realized
ordinary blocks. -/
structure MixFamily (Fm : SimpleZeroForm N) (κ : ℝ) where
  count : ℕ
  ω0 : Fin count → Space N.factor.ordinaryCount
  hω0 : ∀ q, ∃ x ∈ Fm.supp,
    ‖ω0 q - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4
  M : ∀ q, DampedRoom (simpleZeroSpec Fm κ (ω0 q) (hω0 q))
  lib : ∀ q, RetestablePrimitiveLibrary (.mixed (simpleZeroSpec Fm κ (ω0 q) (hω0 q))
    ((M q).certificate rfl))
  cover : ∀ x ∈ Fm.supp, ∃ q,
    ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - ω0 q‖ < (M q).pSlack

theorem exists_mixFamily (Fm : SimpleZeroForm N) (κ : ℝ) : Nonempty (MixFamily Fm κ) := by
  classical
  have hnear : ∀ ω0 ∈ closure (physOrd Fm), ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4 := by
    intro ω0 hω0
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hω0 (Fm.radius / 4)
      (by linarith [Fm.radius_positive])
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by rw [← dist_eq_norm]; exact hdist⟩
  have hroom : ∀ ω0 (h : ω0 ∈ closure (physOrd Fm)),
      ∃ M : DampedRoom (simpleZeroSpec Fm κ ω0 (hnear ω0 h)),
        Nonempty (RetestablePrimitiveLibrary (.mixed (simpleZeroSpec Fm κ ω0 (hnear ω0 h))
          (M.certificate rfl))) := by
    intro ω0 h
    set S := simpleZeroSpec Fm κ ω0 (hnear ω0 h) with hS
    obtain ⟨al, il, pl, hal, hil, hpl, hlib⟩ := damped_room_library S rfl
    have hsr : 0 < S.stateRadius := S.stateRadius_positive
    have hpr : 0 < S.parameterRadius := S.parameterRadius_positive
    obtain ⟨M, hMa, hMi, hMp⟩ := DampedRoom.exists_le (S := S) rfl al (min il (S.stateRadius / 2))
      (min pl (S.parameterRadius / 2)) hal (lt_min hil (by linarith))
      ((min_le_right _ _).trans_lt (by linarith)) (lt_min hpl (by linarith))
      ((min_le_right _ _).trans_lt (by linarith))
    exact ⟨M, hlib M hMa (by rw [hMi]; exact min_le_left _ _) (by rw [hMp]; exact min_le_left _ _)⟩
  choose M hlib using hroom
  set U : ∀ ω0 ∈ closure (physOrd Fm), Set (Space N.factor.ordinaryCount) :=
    fun ω0 h => ball ω0 (M ω0 h).pSlack with hU
  have hUn : ∀ ω0 (h : ω0 ∈ closure (physOrd Fm)), U ω0 h ∈ 𝓝 ω0 :=
    fun ω0 h => ball_mem_nhds _ (M ω0 h).pSlack_pos
  obtain ⟨t, ht⟩ := (physOrd_closure_compact Fm).elim_nhds_subcover' U hUn
  set e := t.equivFin
  refine ⟨{
    count := t.card
    ω0 := fun q => (e.symm q).1.1
    hω0 := fun q => hnear _ (e.symm q).1.2
    M := fun q => M _ (e.symm q).1.2
    lib := fun q => Classical.choice (hlib _ (e.symm q).1.2)
    cover := fun x hx => ?_ }⟩
  have hxω : N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) ∈ closure (physOrd Fm) :=
    subset_closure ⟨x, hx, rfl⟩
  obtain ⟨y, hyt, hcy⟩ := mem_iUnion₂.mp (ht hxω)
  refine ⟨e ⟨y, hyt⟩, ?_⟩
  generalize hy : e.symm (e ⟨y, hyt⟩) = z
  rw [Equiv.symm_apply_apply] at hy
  subst hy
  simpa [hU, mem_ball, dist_eq_norm] using hcy

end Hilbert16.BoxKernels
