import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.Separation.CollarDefects
/-! # The common Taylor room at a selected coefficient occurrence

Source: 03-separation.tex:115–147; 04-calculus.tex:95–109,141–158,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {T : PacketTest F n b Q}

/-- The selected occurrence supplies its evaluation domain at the point. -/
theorem selectedBackgroundChild_domain (E : PacketEvaluation C T) (refines : R.Refines Q)
    {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (demand : T.BackgroundDemandAt R l sign α z) : z ∈ E.backgroundRawDomain l sign α := by
  obtain ⟨u, listed, side, node, label, owner, point⟩ := demand
  simpa only [side, label] using cover.2 u (refines.2.2.2.1 u listed) l node owner point

/-- In a common room the factor has the jets of the actual background use. -/
theorem selectedBackgroundChild_room_subJetBound
    (E : PacketEvaluation C T) (refines : R.Refines Q)
    {sign : Bool} {j : Fin m} {terms : List (TaylorTerm m j.val)}
    (S : TaylorRoom C sign j terms) (lift : S.room.lift = E.lift sign j)
    {z : ℂ} (cover : T.CoverAt E.domain E.backgroundRawDomain z) (point : T.input z ∈ S.domain)
    (f : Fin m × Space j.val) (selected : f ∈ termFactors terms)
    (demand : T.BackgroundDemandAt R f.1 sign ⟨j.castSucc, f.2⟩ z)
    {word : List (ComplexDerivativeSlot (n + k))} {L : ℝ}
    (growth : ∀ u, u.Sublist word →
      logPlusNorm ((E.backgroundRaw f.1 sign ⟨j.castSucc, f.2⟩).jet u z) ≤ L) :
    SubJetBound (fun x => (S.valuation x).factor f) (T.input z) word (Real.exp L) := by
  have value : (fun x => (S.valuation x).factor f) = fun x => S.factorValue x ⟨f, selected⟩ := by
    funext x
    simp [TaylorRoom.valuation, selected]
  rw [value]
  intro u subword
  rw [TaylorRoom.factor_jet_at E S lift point ⟨f, selected⟩
    (selectedBackgroundChild_domain E refines cover demand) u]
  exact Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le (growth u subword)

#print axioms selectedBackgroundChild_domain
#print axioms selectedBackgroundChild_room_subJetBound

end Hilbert16.ExponentialMonomial
