import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.TaylorCoverage
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
/-! # A common Taylor room from factor domains at one point -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Pointwise factor domains suffice for a finite common room. Obtain the
current room from exists_band_room. Choose each factor representative from
its locally_represented witness at z, then use backgroundRaw_lift. Intersect
the finitely many actual domains through TaylorRoom.mem_domain; a domain
inclusion on the whole band is unnecessary.
Source: 04-calculus.tex:90–109,291–308,315–346. -/
theorem exists_pointTaylorRoom {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val)) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain)
    (hfac : ∀ f ∈ termFactors terms,
      z ∈ E.backgroundRawDomain f.1 sign ⟨band.castSucc, f.2⟩) :
    ∃ S : TaylorRoom C sign band terms,
      T.input z ∈ S.domain ∧ S.room.lift = E.lift sign band := by
  classical
  obtain ⟨room, hx, hroom_lift, -, -⟩ := exists_band_room E sign band hz
  have hfacRep : ∀ f : termFactors terms, ∃ s :
      ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).Representative,
      ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).tag s = E.lift sign band ∧
        T.input z ∈ ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).domain s := by
    intro f
    have hzD := hfac f.1 f.2
    obtain ⟨W', s, _, hzW', hstag, hsloc⟩ :=
      (E.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩).locally_represented z hzD
    exact ⟨s, hstag.trans (E.backgroundRaw_lift f.1.1 sign band f.1.2),
      (hsloc z ⟨hzW', hzD⟩).1⟩
  choose s hs_tag hs_mem using hfacRep
  let Rt : TaylorRoom C sign band terms :=
    { room := room
      factor := s
      factor_lift := fun f => (hs_tag f).trans hroom_lift.symm }
  exact ⟨Rt, (Rt.mem_domain _).mpr ⟨hx, hs_mem⟩, hroom_lift⟩

end Hilbert16.ExponentialMonomial
