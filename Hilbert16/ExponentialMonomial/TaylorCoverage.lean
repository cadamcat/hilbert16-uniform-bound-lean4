import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorAtlas
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
/-!
# Local coverage of Taylor raws by an old evaluation

An old evaluation supplies, near each point of a band room, the current
logarithms and backgrounds and every evaluated background-atlas raw at one
common lift. Wherever the factors of a list of terms are evaluated, the Taylor
raw of that list therefore has a representative with the band lift.
Source: 04-calculus.tex:95–109,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Use the representatives of the Taylor factors at the selected
point on this band. Source: 04-calculus.tex:95–109,315–354. -/
theorem taylorLifted_coverage_at {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain)
    (hfac : ∀ f ∈ termFactors terms,
      z ∈ E.backgroundRawDomain f.1 sign ⟨band.castSucc, f.2⟩) :
    Nonempty (RepresentativeAt (taylorLifted C sign band terms) (E.lift sign band) (T.input z)) := by
  classical
  obtain ⟨W, r, _, hzW, htag, hloc⟩ := bandMonomial_local_coverage E sign band 0 z hz
  have hfacRep : ∀ f : termFactors terms, ∃ s :
      ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).Representative,
      ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).tag s = E.lift sign band ∧
        T.input z ∈ ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).domain s := by
    intro f
    have hzD := hfac f.1 f.2
    obtain ⟨W', s, _, hzW', hstag, hsloc⟩ :=
      (E.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩).locally_represented z hzD
    refine ⟨s, hstag.trans (E.backgroundRaw_lift f.1.1 sign band f.1.2), (hsloc z ⟨hzW', hzD⟩).1⟩
  choose s hs_tag hs_mem using hfacRep
  let Rt : TaylorRoom C sign band terms :=
    { room := r
      factor := s
      factor_lift := fun f => (hs_tag f).trans htag.symm }
  refine ⟨⟨Rt, ?_, htag⟩⟩
  exact (Rt.mem_domain _).mpr ⟨(hloc z ⟨hzW, hz⟩), hs_mem⟩

/-- Restrict a full family of representatives to the given point.
Source: 04-calculus.tex:95–109,315–354. -/
theorem taylorLifted_coverage {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val))
    (hfac : ∀ f ∈ termFactors terms,
      (T.geometry.room sign band).domain ⊆ E.backgroundRawDomain f.1 sign ⟨band.castSucc, f.2⟩)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain) :
    Nonempty (RepresentativeAt (taylorLifted C sign band terms) (E.lift sign band) (T.input z)) :=
  taylorLifted_coverage_at E sign band terms hz (fun f hf => hfac f hf hz)

#print axioms taylorLifted_coverage

end Hilbert16.ExponentialMonomial
