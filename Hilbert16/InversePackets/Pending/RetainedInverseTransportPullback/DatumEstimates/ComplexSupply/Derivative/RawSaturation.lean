import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SaturatedEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
/-! # Raw representative extensions with fixed cutoffs

Source: 04-calculus.tex:93–109,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Extend the raw and background raw representative domains, keeping the
entire cutoff evaluations and their original domains. -/
def derivativeRawSaturatedEvaluation (E : PacketEvaluation C T) : PacketEvaluation C T :=
  { derivativeSaturatedEvaluation E (fun c => (E.cutoff c).lift) with
    cutoffDomain := E.cutoffDomain
    cutoff := E.cutoff }

/-- Every atom retains its determination, including each fixed cutoff. -/
theorem derivativeRawSaturatedEvaluation_atom_lift (E : PacketEvaluation C T)
    (a : PacketAtom C) :
    (a.evaluation (derivativeRawSaturatedEvaluation E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

/-- Raw extension leaves each cutoff evaluation literally unchanged. -/
theorem derivativeRawSaturatedEvaluation_cutoff (E : PacketEvaluation C T) (c : C.Cutoff) :
    (derivativeRawSaturatedEvaluation E).cutoffDomain c = E.cutoffDomain c ∧
      HEq ((derivativeRawSaturatedEvaluation E).cutoff c) (E.cutoff c) :=
  ⟨rfl, HEq.rfl⟩

variable {Q : PacketCore Tag F n b} {W O : PacketRequest m n k b}
  {A : PacketTest F n b O}

/-- Retain the actual source domains after extending only raw representatives. -/
def derivativeSourceRawSaturation (h : W.Refines O) (source : PacketEvaluation C A)
    (E : PacketEvaluation Q (A.weaken h)) : PacketEvaluation Q (A.weaken h) :=
  derivativeSourceIntersection h source (derivativeRawSaturatedEvaluation E)

/-- Every raw sample in the ordinary/path domain survives the extension and
source intersection when the source contains it. -/
theorem derivativeSourceRawSaturation_raw_sample (h : W.Refines O)
    (source : PacketEvaluation C A) (E : PacketEvaluation Q (A.weaken h))
    {R₀ : PacketRequest m n k b} {T₀ : PacketTest F n b R₀}
    (old : PacketEvaluation Q T₀) (sign : Bool) (α : PacketLabel m)
    {z : ℂ} (hz : z ∈ old.domain sign α)
    (htag : (old.raw sign α).lift = (E.raw sign α).lift)
    (hinput : A.input z = T₀.input z)
    (hbase : z ∈ A.ordinary.domain ∩ A.path.domain)
    (hsource : z ∈ source.domain sign α) :
    z ∈ (derivativeSourceRawSaturation h source E).domain sign α := by
  exact ⟨derivativeRepresentativeDomain_transfer (T := A.weaken h)
    (old.raw sign α) hz htag hinput hbase, hsource⟩

/-- The corresponding retention holds for every background raw label. -/
theorem derivativeSourceRawSaturation_background_sample (h : W.Refines O)
    (source : PacketEvaluation C A) (E : PacketEvaluation Q (A.weaken h))
    {R₀ : PacketRequest m n k b} {T₀ : PacketTest F n b R₀}
    (old : PacketEvaluation Q T₀) (l : Fin m) (sign : Bool) (α : PacketLabel m)
    {z : ℂ} (hz : z ∈ old.backgroundRawDomain l sign α)
    (htag : (old.backgroundRaw l sign α).lift = (E.backgroundRaw l sign α).lift)
    (hinput : A.input z = T₀.input z)
    (hbase : z ∈ A.ordinary.domain ∩ A.path.domain)
    (hsource : z ∈ source.backgroundRawDomain l sign α) :
    z ∈ (derivativeSourceRawSaturation h source E).backgroundRawDomain l sign α := by
  exact ⟨derivativeRepresentativeDomain_transfer (T := A.weaken h)
    (old.backgroundRaw l sign α) hz htag hinput hbase, hsource⟩

end Hilbert16.InversePackets.DatumEstimates
