import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Actual open domains for zero defects -/

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {E : PacketEvaluation C T} {H : RateThreshold m}

/-- A background use keeps the owner of the actual occurrence, even if
the representative belongs to the next depth.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem PacketTest.CoverAt.background {z : ℂ}
    {domain : Bool → PacketLabel m → Set ℂ}
    {bg : Fin m → Bool → PacketLabel m → Set ℂ}
    (h : T.CoverAt domain bg z) {l : Fin m} {sign : Bool} {α : PacketLabel m}
    (demand : T.BackgroundDemandAt R l sign α z) : z ∈ bg l sign α := by
  obtain ⟨v, hv, rfl, hb, rfl, ho, hz⟩ := demand
  exact h.2 v hv l hb ho hz

/-- At every requested source point a representative is available on an
open atom domain. The point may lie on the side of the admitted band.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:95–127. -/
theorem requestedSource_open_domain (E : PacketEvaluation C T)
    {sign : Bool} {j : Fin m} {a : PacketAtom C}
    (requested : RequestedSourceObject R sign j a)
    (cover : ∀ z, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z) :
    IsOpen (a.domain E) ∧ T.sourceRegion H sign j a ⊆ a.domain E := by
  rcases requested with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
  · exact ⟨E.domain_open sign _, fun z hz => (cover z hz.1.2).1 sign _ hz.2⟩
  · exact ⟨(T.geometry.room sign j).isOpen_domain, fun _ hz => hz.1.1.1⟩
  · exact ⟨E.backgroundRawDomain_open l sign _, fun z hz =>
      (cover z hz.1.2).background (l := l) (sign := sign) (α := ⟨j.castSucc, α⟩) hz.2⟩

/-- Zero defects on the actual source region give the empty sum there.
Source: 03-separation.tex:174–205 and 04-calculus.tex:101–127,407–415. -/
def sourceDecompositionOfZeroOn (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (a : PacketAtom C) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (domain : T.sourceRegion H sign j a ⊆ a.domain E)
    (zero : ∀ z ∈ T.sourceRegion H sign j a, liftedDefect (a.evaluation E) word direction z = 0) :
    SourceDecomposition E sign j a word direction H where
  count := 0
  source := Fin.elim0
  atom_domain := domain
  exact_sum := by intro z hz; simpa using zero z hz
  root_count := fun _ => rfl

end Hilbert16.Blueprint
