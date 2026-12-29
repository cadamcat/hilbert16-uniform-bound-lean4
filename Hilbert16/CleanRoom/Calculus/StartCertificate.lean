import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.CleanRoom.Root
/-! # The chart identity of a restriction of a framed core

A core whose real scales and backgrounds are those of a chart, and whose real room holds a tail of the references of the
chart, has that tail as a regime (`referencesRegime`). A restriction of the core keeps a tail of every regime, so it
holds a tail of the references (`covered_of_restriction`). A field whose real room lies in the domain of the chart, with
the scales and backgrounds of the chart and a tail of the references, is identified with the chart
(`fieldFlagIdentity_of_framed`), the converse of `RootCertificate.framed`.
Source: `02-flags.tex:25–49,92–105`; `04-calculus.tex:223–241,1107–1125`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A tail of the references of a chart inside the real room of a core with the scales and backgrounds of the chart is a
regime of the core. -/
def referencesRegime (K : PacketCore Tag F n b) (C : RealFlagCoordinates F n b)
    (same : ∀ x ∈ K.realDomain, K.realScaleFunction x = C.scale x ∧
      K.realBackgroundFunction x = C.background (packetOrdinaryInput x))
    (N : ℕ) (tail : ∀ q, C.reference (q + N) ∈ K.realDomain) : PacketRegimeWitness K where
  point q := C.reference (q + N)
  admissible := tail
  ordinary_converges := C.ordinary_limit.comp (tendsto_add_atTop_nat N)
  flag := C.flag.tail N
  flag_saturated := C.flag_saturated.tail N
  flag_scale q i := by
    change C.flag.scale (q + N) i = _
    rw [C.reference_scale, ← (same _ (tail q)).1]
    exact K.realScale_identity _ (tail q) i
  flag_background q i := by
    change C.flag.background (q + N) i = _
    rw [C.reference_background, K.realBackground_identity _ (tail q) i, Complex.ofReal_re, (same _ (tail q)).2]
    rfl

/-- A restriction of a core with the scales and backgrounds of a chart, whose real room holds a tail of the references,
holds a tail of the references. -/
theorem covered_of_restriction {K D : PacketCore Tag F n b} {C : RealFlagCoordinates F n b}
    (same : ∀ x ∈ K.realDomain, K.realScaleFunction x = C.scale x ∧
      K.realBackgroundFunction x = C.background (packetOrdinaryInput x))
    (covered : ∀ᶠ q in atTop, C.reference q ∈ K.realDomain) (cut : PacketRestriction K D) :
    ∀ᶠ q in atTop, C.reference q ∈ D.realDomain := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp covered
  have tail (q : ℕ) : C.reference (q + N) ∈ K.realDomain := hN (q + N) (Nat.le_add_left N q)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (packetRestriction_eventually_mem_regime cut
    (referencesRegime K C same N tail) (PacketRequest.nonempty m n k b).some)
  refine eventually_atTop.mpr ⟨M + N, fun q hq => ?_⟩
  have at_q : C.reference (q - N + N) ∈ D.realDomain := hM (q - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega : N ≤ q)] at at_q

/-- A field whose real room lies in the domain of a chart, with the scales and backgrounds of the chart and a tail of the
references, is identified with the chart. -/
theorem fieldFlagIdentity_of_framed {X : RealPacketField Tag F n b} {C : RealFlagCoordinates F n b}
    (domain : X.core.realDomain ⊆ C.domain)
    (same : ∀ x ∈ X.core.realDomain, X.core.realScaleFunction x = C.scale x ∧
      X.core.realBackgroundFunction x = C.background (packetOrdinaryInput x))
    (covered : ∀ᶠ q in atTop, C.reference q ∈ X.core.realDomain) : FieldFlagIdentity X C where
  domain := domain
  scales x hx := by
    funext i
    unfold RealPacketField.scale
    rw [dite_eq_left hx, ← X.core.realScale_identity x hx i, (same x hx).1]
  backgrounds x hx i := by
    rw [X.core.realBackground_identity x hx i, (same x hx).2]
    rfl
  covered := covered

/-- The free room of a field inside a chart lies in the free room of the chart. -/
theorem free_subset_of_fieldFlag {P : RealPacketField Tag F n b} {C : RealFlagCoordinates F n b}
    (h : FieldFlagIdentity P C) : P.core.freeDomain ⊆ C.freeDomain := fun v hv => by
  have mem : Fin.append b v ∈ P.core.realDomain := by
    refine (P.core.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [Fin.append_left] using P.core.ordinary_contains
    · simpa only [Fin.append_right] using hv
  simpa only [Fin.append_right] using (h.domain mem).2

end Hilbert16.CleanRoom
