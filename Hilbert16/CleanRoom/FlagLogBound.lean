import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.EliminationNumerics.MonomialAnchors
import Hilbert16.EliminationNumerics.Monomials
/-! # The scales used by a two-sided moderate generator

The first nonzero coefficient controls the logarithm of the monomial.
Every scale from that position onwards is bounded by a constant times
one plus the absolute logarithm of the reference width. The flag used
here is the actual flag of the selected endpoint.
Source: `05-elimination.tex:69–82,118–131,156–173,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

namespace Factors

variable {m : ℕ} {u : ℕ → Space m} {γ : Space m} {w : ℕ → ℝ}

theorem moderate.log_sum (h : moderate γ u w) (pos : ∀ᶠ i in atTop, 0 < w i) :
    ∃ N : ℕ, ∀ᶠ i in atTop, |∑ j, γ j * u i j| ≤ N * |Real.log (w i)| := by
  obtain ⟨N, bound⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [bound, pos] with i hi hp
  have lo := Real.log_le_log (pow_pos hp N) hi.1
  have up := Real.log_le_log (pow_pos hp N) hi.2
  rw [Real.log_pow, Real.log_exp] at lo
  rw [Real.log_pow, Real.log_inv, Real.log_exp, neg_neg] at up
  have lower := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (w i))) (Nat.cast_nonneg N)
  rw [mul_neg] at lower
  exact abs_le.mpr ⟨lower.trans up, by linarith⟩

theorem moderate.scales {M K : ℕ} {G : FlagSignature M K} (A : FlagSequence G)
    (same : m = M) (values : ∀ a j, u a j = A.scale a (Fin.cast same j))
    (h : moderate γ u w) (pos : ∀ᶠ i in atTop, 0 < w i)
    (j : Fin m) (nz : γ j ≠ 0) (first : ∀ l, l < j → γ l = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ l, j ≤ l →
      u i l ≤ B * (1 + |Real.log (w i)|) := by
  subst M
  have eq : u = A.scale := funext fun a => funext (values a)
  subst u
  obtain ⟨N, sums⟩ := h.log_sum pos
  have hp := half_pos (abs_pos.mpr nz)
  have tail : ∀ᶠ i in atTop, ∀ l, j ≤ l → A.scale i l ≤ A.scale i j := by
    refine eventually_all.mpr fun l => ?_
    by_cases lt : j < l
    · filter_upwards [(A.hierarchy j l lt).eventually (ge_mem_nhds one_pos)] with i hi _
      simpa only [one_mul] using (div_le_iff₀ (A.positive i j)).mp hi
    · exact Eventually.of_forall fun _ hle => le_of_eq (by rw [le_antisymm hle (not_lt.mp lt)])
  refine ⟨(N : ℝ) / (|γ j| / 2), by positivity, ?_⟩
  filter_upwards [tail, sums, flag_dominant A γ j first hp] with i ht hs hd l hl
  have low := (abs_sub_abs_le_abs_sub (γ j * A.scale i j) (∑ l, γ l * A.scale i l))
  rw [abs_sub_comm, abs_mul, abs_of_pos (A.positive i j)] at low
  refine (ht l hl).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith [Nat.cast_nonneg (α := ℝ) N]

end Factors

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

theorem Segment.hit_flag (C : Segment X I E) (i : ℕ) (j : Fin I.m) :
    I.field.core.realScaleFunction (C.hitAt I C.earlier i) j =
      E.anchors.flag.scale i (Fin.cast C.sameFlag j) := by
  obtain ⟨hm, eq⟩ := C.earlier.current
  have e := eq (E.anchors.point i) (E.anchors.admissible i) (Fin.cast C.sameFlag j)
  rw [Fin.cast_cast, Fin.cast_eq_self, RealPacketField.scale_eq_real _ _
    (C.earlier.inside _ (E.anchors.admissible i)), RealPacketField.scale_eq_real E.field _
    (E.anchors.admissible i)] at e
  exact e.trans ((E.field.core.realScale_identity _ (E.anchors.admissible i) _).trans
    (E.anchors.flag_scale i _).symm)

#print axioms Factors.moderate.log_sum
#print axioms Factors.moderate.scales
#print axioms Segment.hit_flag

end Hilbert16.CleanRoom
