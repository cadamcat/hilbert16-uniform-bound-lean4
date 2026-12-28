import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.WidthScale
/-! # Removing a regular unit from a power comparison

On the original hit the positive limiting unit eventually dominates
the strict width monomial. Twice the prescribed exponent therefore
suffices to replace the powered width by this monomial. The power
comparison then depends only on the ordered flag coordinates.
Source: `05-elimination.tex:120–131,156–173,233–245,283–302`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Factors

variable {m : ℕ} {u w : ℕ → ℝ} {a : ℕ → Space m} {γ ν : Space m}

theorem moderate.remove_unit {p : ℕ} {c : ℝ} (hc : 0 < c)
    (limit : Tendsto u atTop (𝓝 c)) (small : Tendsto (exponential ν ∘ a) atTop (𝓝 0))
    (fact : ∀ i, w i = (u i * exponential ν (a i)) ^ p) (h : moderate γ a w) :
    moderate γ a (exponential ν ∘ a) := by
  obtain ⟨N, both⟩ := h
  refine ⟨2 * p * N, ?_⟩
  filter_upwards [both, (tendsto_order.1 small).2 (c / 2) (half_pos hc),
    (tendsto_order.1 limit).1 (c / 2) (half_lt_self hc)] with i hi hs hu
  have pos := exponential_pos ν (a i)
  have pay : (exponential ν ∘ a) i ^ (2 * p * N) ≤ w i ^ N := by
    rw [fact, pow_mul, pow_mul, Function.comp_apply, sq]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hs.trans hu).le pos.le) _) _
  exact ⟨pay.trans hi.1, pay.trans hi.2⟩

theorem moderate.transfer_coordinates {m M N K K' : ℕ}
    {F : FlagSignature M K} {G : FlagSignature N K'} (A : FlagSequence F) (B : FlagSequence G)
    {u v : ℕ → Space m} (hm : m = M) (hn : m = N)
    (left : ∀ t j, u t j = A.scale t (Fin.cast hm j))
    (right : ∀ t j, v t j = B.scale t (Fin.cast hn j)) {γ ν : Space m}
    (moderate : moderate γ u (exponential ν ∘ u)) :
    Factors.moderate γ v (exponential ν ∘ v) := by
  subst M N
  obtain rfl : u = A.scale := funext fun i => funext (left i)
  obtain rfl : v = B.scale := funext fun i => funext (right i)
  exact moderate.flag_transfer A B

end Factors

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E Z : Endpoint source}
  {ν γ : Space I.m}

theorem Endpoint.Earlier.transport_moderate (h : I.Earlier E) (g : I.Earlier Z)
    (test : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point)
      (monomialValue I.field ν ∘ I.inputAt E h ∘ E.anchors.point)) :
    Factors.moderate γ (I.field.scale ∘ I.inputAt Z g ∘ Z.anchors.point)
      (monomialValue I.field ν ∘ I.inputAt Z g ∘ Z.anchors.point) := by
  obtain ⟨hm, read⟩ := h.current
  obtain ⟨hn, read'⟩ := g.current
  refine Factors.moderate.transfer_coordinates E.anchors.flag Z.anchors.flag hm.symm hn.symm
    ?_ ?_ test
  · intro i j
    have eq := read _ (E.anchors.admissible i) (Fin.cast hm.symm j)
    rw [Fin.cast_cast, Fin.cast_eq_self, RealPacketField.scale_eq_real E.field _
      (E.anchors.admissible i)] at eq
    exact eq.trans ((E.field.core.realScale_identity _ (E.anchors.admissible i) _).trans
      (E.anchors.flag_scale i _).symm)
  · intro i j
    have eq := read' _ (Z.anchors.admissible i) (Fin.cast hn.symm j)
    rw [Fin.cast_cast, Fin.cast_eq_self, RealPacketField.scale_eq_real Z.field _
      (Z.anchors.admissible i)] at eq
    exact eq.trans ((Z.field.core.realScale_identity _ (Z.anchors.admissible i) _).trans
      (Z.anchors.flag_scale i _).symm)

#print axioms Factors.moderate.remove_unit
#print axioms Factors.moderate.transfer_coordinates
#print axioms Endpoint.Earlier.transport_moderate

end Hilbert16.CleanRoom
