import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Covers
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormExists
import Hilbert16.BoxKernels.SimpleZero.MixExplicit
import Hilbert16.BoxKernels.SimpleZero.MixFamily
import Hilbert16.BoxKernels.SimpleZero.MixSmallCover
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.SimpleZero.Readings
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# The terminal catalog of a simple-root box with zero time exponent

The damped mixed libraries have explicit rooms, bounded below by a function
of the room data alone. For the damped specs of a root branch these data are
the ordinary dimension, the profile rates, the field bound and the radius of
the form, which range over a finite set once the analytic frame is fixed.
Taking the form size below the resulting lower room, every actual subarc
starting on the branch has realized profiles and linear states inside every
library room, and positive clock length because the clock is strictly
monotone along actual paths. One untrimmed damped mixed letter family
therefore covers every subarc: all clock regimes of the source are admitted
by the damped certificate.
Source: 10-terminal.tex:76–80,220–264; 08-mixed.tex:41–64.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace SimpleZeroForm

variable (Fm : SimpleZeroForm N)

/-- An actual subarc starting on the branch has positive clock length: the
clock has nonvanishing derivative along it. -/
theorem lengthOf_pos {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ScalarSubarc P V curve start finish)
    (hsupp : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp) :
    0 < Fm.lengthOf V curve start finish := by
  have hsup := Fm.supp_path V h.degree curve start finish (fun s _ => h.solution s) h.admissible hsupp
  have hdyn := Fm.dynamics V h.degree curve start finish (fun s _ => h.solution s) hsup
  have hd : ∀ s ∈ Icc start finish, ∃ θ' : ℝ, HasDerivAt (Fm.clockAt V curve) θ' s ∧ θ' ≠ 0 :=
    fun s hs => by
      obtain ⟨θ', h1, h2, -⟩ := hdyn s hs
      exact ⟨θ', h1, h2⟩
  choose! θ' hθ' hθ'ne using hd
  unfold lengthOf
  refine abs_pos.mpr (sub_ne_zero.mpr fun heq => ?_)
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero h.ordered
    (fun s hs => (hθ' s hs).continuousAt.continuousWithinAt) heq.symm
    (fun s hs => hθ' s (Ioo_subset_Icc_self hs))
  exact hθ'ne c (Ioo_subset_Icc_self hc) hc0

/-- Realized profiles and linear states along an actual subarc starting on the
branch are bounded by the form size. -/
theorem smallEnds_of_size {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ScalarSubarc P V curve start finish)
    (hsupp : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp)
    {δ : ℝ} (hδ : Fm.size < δ) : Fm.SmallEnds δ V curve start finish := by
  have hsup := Fm.supp_path V h.degree curve start finish (fun s _ => h.solution s) h.admissible hsupp
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hprof : ∀ t ∈ Icc start finish, ∀ jj, |Fm.profAt V curve t jj| < δ := by
    intro t ht jj
    have := Fm.phys_prof _ (hsup t ht) jj
    rw [append_castAdd_param] at this
    exact this.trans_lt hδ
  have hlin : ∀ t ∈ Icc start finish, |Fm.linAt V curve t| < δ := by
    intro t ht
    have := Fm.phys_lin _ (hsup t ht)
    rw [append_castAdd_param] at this
    exact this.trans_lt hδ
  exact ⟨Fm.lengthOf_pos h hsupp, fun jj => ⟨hprof start hst jj, hprof finish hfi jj⟩,
    hlin start hst, hlin finish hfi⟩

end SimpleZeroForm

/-- With the form size below the explicit lower room of its damped specs, the
damped mixed letters of both orientations cover every subarc starting on the
branch. Source: 10-terminal.tex:220–264. -/
theorem simple_zero_branch_cover (κl : MixedRoomData → ℝ) (hκl : ∀ D, 0 < κl D)
    (hlib : ∀ (S : MixedSpec) (hdamp : S.damped = true),
      Nonempty (RetestablePrimitiveLibrary
        (.mixed S ((DampedRoom.ofLow S (S.damped_center hdamp) κl hκl).certificate hdamp))))
    (Fm : SimpleZeroForm N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) {δ : ℝ}
    (hδ : δ ≤ dampedLow κl (zeroRoomData N.factor.ordinaryCount N.profiles.count
      N.profiles.clockPower (2 * Fm.rem.bound) Fm.radius))
    (hsize : Fm.size < δ) :
    SubarcCover P (fun V curve start finish =>
      Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp) := by
  obtain ⟨F1, h1⟩ := exists_mixFamily_low κl hκl hlib Fm 1
  obtain ⟨F2, h2⟩ := exists_mixFamily_low κl hκl hlib Fm (-1)
  have e1 : (|(1 : ℝ)| + 1) * Fm.rem.bound = 2 * Fm.rem.bound := by norm_num
  have e2 : (|(-1 : ℝ)| + 1) * Fm.rem.bound = 2 * Fm.rem.bound := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  have c1 := mixed_small_cover_of_family Fm L0 (by norm_num) F1 (δ := δ)
    (fun q => ⟨hδ.trans (h1 q).1, hδ.trans (h1 q).2⟩)
  have c2 := mixed_small_cover_of_family Fm L0 (by norm_num) F2 (δ := δ)
    (fun q => ⟨hδ.trans (h2 q).1, hδ.trans (h2 q).2⟩)
  refine (c1.union c2).mono ?_
  intro V curve start finish h hs
  have hsm := Fm.smallEnds_of_size h hs hsize
  obtain ⟨K, -, hKdom, hK⟩ := Fm.phys_dom
  have hw := hKdom (hK _ hs)
  rw [append_castAdd_param] at hw
  have hb0 := Fm.bbar_ne _ hw
  rcases lt_or_gt_of_ne hb0 with hneg | hpos
  · exact Or.inl ⟨hs, by simp only [one_mul]; exact hneg, hsm⟩
  · exact Or.inr ⟨hs, by simp only [neg_mul, one_mul, neg_lt_zero]; exact hpos, hsm⟩

/-- The explicit lower rooms of the zero-exponent branches of boxes fitting a
frame, with fixed radius and field bound, have a common positive lower bound:
they range over finitely many room data. -/
theorem exists_zero_room_lower (F : TerminalAnalyticFrame) (κl : MixedRoomData → ℝ)
    (hκl : ∀ D, 0 < κl D) {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    ∃ δ > 0, ∀ (k n : ℕ) (r : Fin n → ℚ), k ≤ F.argumentCountBound → n ≤ F.profileCountBound →
      (∀ j, r j ∈ F.profilePowers.image Prod.fst) →
      δ ≤ dampedLow κl (zeroRoomData k n r (2 * M) R) := by
  classical
  let I := Σ (_ : Fin (F.argumentCountBound + 1)) (n : Fin (F.profileCountBound + 1)),
    Fin n → (F.profilePowers.image Prod.fst)
  let f : I → ℝ := fun i =>
    dampedLow κl (zeroRoomData i.1 i.2.1 (fun j => (i.2.2 j : ℚ)) (2 * M) R)
  have hf : ∀ i, 0 < f i := by
    intro i
    apply dampedLow_pos _ _ (hκl _)
    · show 0 < R / 4; positivity
    · show 0 < R / 2; positivity
    · show 0 < 1 / (1 + ∑ j, 1 / |(((i.2.2 j : ℚ)) : ℝ)|)
      have : 0 ≤ ∑ j, 1 / |(((i.2.2 j : ℚ)) : ℝ)| := Finset.sum_nonneg fun j _ => by positivity
      positivity
    · show 0 < 2 * M; positivity
  obtain ⟨δ, hδ, hle⟩ := exists_pos_lower f hf
  refine ⟨δ, hδ, fun k n r hk hn hr => ?_⟩
  exact hle ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨n, Nat.lt_succ_of_le hn⟩, fun j => ⟨r j, hr j⟩⟩

/-- Finitely many root branches covering the piece, with sizes below the
explicit lower room, give its catalog. Source: 10-terminal.tex:196–264. -/
theorem simple_zero_catalog_of_forms (κl : MixedRoomData → ℝ) (hκl : ∀ D, 0 < κl D)
    (hlib : ∀ (S : MixedSpec) (hdamp : S.damped = true),
      Nonempty (RetestablePrimitiveLibrary
        (.mixed S ((DampedRoom.ofLow S (S.damped_center hdamp) κl hκl).certificate hdamp))))
    {n : ℕ} (Fm : Fin n → SimpleZeroForm N) (hcov : ∀ x ∈ P.region, ∃ i, x ∈ (Fm i).supp)
    {δ : ℝ} (hδ : ∀ i, δ ≤ dampedLow κl (zeroRoomData N.factor.ordinaryCount N.profiles.count
      N.profiles.clockPower (2 * (Fm i).rem.bound) (Fm i).radius))
    (hsize : ∀ i, (Fm i).size < δ)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) : Nonempty (TerminalPieceCatalog P) := by
  refine (SubarcCover.iUnion_fin fun i =>
    simple_zero_branch_cover κl hκl hlib (Fm i) L0 (hδ i) (hsize i)).catalog ?_
  intro V curve start finish h
  exact hcov _ (h.admissible start (left_mem_Icc.mpr h.ordered.le))

end Hilbert16.BoxKernels
