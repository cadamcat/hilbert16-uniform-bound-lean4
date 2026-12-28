import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real identities and signed germs of ordinary pullbacks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

/-- Pull the old coefficients back by the actual ordinary map,
in both signs. The choice of representative for the old germ
does not affect the resulting germ.
Source: `04-calculus.tex:197–205,233–241,1089–1105,1121–1133`. -/
theorem ordinaryGerms_pullback (φ : Space l → Space n)
    (analytic : AnalyticAt ℝ φ c) (base : φ c = b)
    {A : PairedArray m n b} {Z : PairedArray m l c}
    (coeff : ∀ sign ν, (Z sign).coeff ν =
      ComplexOrdinaryGerm.pullback φ analytic base ((A sign).coeff ν)) :
    ordinaryGerms φ A Z := by
  intro sign ν
  let f : Germ (𝓝 b) ℂ := (A sign).coeff ν
  have ht : Tendsto φ (𝓝 c) (𝓝 b) := base ▸ analytic.continuousAt
  have out : ((Quotient.out f : Space n → ℂ) : Germ (𝓝 b) ℂ) = f := Quotient.out_eq f
  rw [coeff]
  change f.compTendsto φ ht = ((Quotient.out f ∘ φ) : Germ (𝓝 c) ℂ)
  exact (congrArg (fun g : Germ (𝓝 b) ℂ => g.compTendsto φ ht) out).symm

/-- A linear pullback has both directions of the local
representative correspondence on the full inverse image.
Source: `04-calculus.tex:95–109,1107–1137`. -/
theorem localPullback_linear (π : ComplexSpace (l+k) →L[ℂ] ComplexSpace (n+k))
    (old : LiftedFunction Tag (n+k)) :
    localPullback (n := n) (l := l) (k := k) π old (old.linearPullback π) := by
  constructor
  · intro r x hx
    exact ⟨⟨r,hx,rfl⟩,EventuallyEq.rfl⟩
  · intro t x u
    exact ⟨⟨u.representative,u.contains,u.same_lift⟩,EventuallyEq.rfl⟩

theorem scalar_scale (P : RealPacketField Tag F n b) (x : Space (n+k))
    (hx : x ∈ P.core.realDomain) :
    P.core.realFunction x = (P.value x : ℂ) ∧ P.core.realScaleFunction x = P.scale x := by
  refine ⟨(P.core.realFunction_identity x hx).symm.trans (P.actual x hx),?_⟩
  funext j
  rw [RealPacketField.scale,dite_eq_left hx,P.core.realScale_identity x hx j]

#print axioms ordinaryGerms_pullback
#print axioms localPullback_linear
#print axioms scalar_scale

end Hilbert16.CleanRoom.Stage
