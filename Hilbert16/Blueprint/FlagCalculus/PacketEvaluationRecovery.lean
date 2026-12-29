import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RepresentativeProjections
/-! # Old packet evaluations from retained raw representative metadata -/

noncomputable section

namespace Hilbert16.Blueprint

/-- A newly constructed packet retains the original representative
metadata at EVERY raw prefix. Backgrounds, logarithms and cutoffs also
retain their actual values. This is stronger than an identity of central
functions and is checked on the constructed representative types.
Source: 04-calculus.tex:90–127,245–313,1006–1105. -/
structure PacketRepresentativeProjection {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C Q : PacketCore Tag F n b) where
  raw : ∀ sign α, LiftedRepresentativeProjection (C.raw sign α) (Q.raw sign α)
  background : ∀ sign j l,
    LiftedRepresentativeProjection (C.background sign j l) (Q.background sign j l)
  background_value : ∀ sign j l r x, x ∈ (Q.background sign j l).domain r →
    (C.background sign j l).value ((background sign j l).representative r) x =
      (Q.background sign j l).value r x
  logarithm : ∀ sign j l,
    LiftedRepresentativeProjection (C.logarithm sign j l) (Q.logarithm sign j l)
  logarithm_value : ∀ sign j l r x, x ∈ (Q.logarithm sign j l).domain r →
    (C.logarithm sign j l).value ((logarithm sign j l).representative r) x =
      (Q.logarithm sign j l).value r x
  backgroundRaw : ∀ l sign α,
    LiftedRepresentativeProjection ((C.backgroundAtlas l).raw sign α)
      ((Q.backgroundAtlas l).raw sign α)
  backgroundRaw_value : ∀ l sign α r x, x ∈ ((Q.backgroundAtlas l).raw sign α).domain r →
    ((C.backgroundAtlas l).raw sign α).value
      ((backgroundRaw l sign α).representative r) x =
        ((Q.backgroundAtlas l).raw sign α).value r x
  cutoffIndex : C.Cutoff → Q.Cutoff
  cutoff : ∀ c, LiftedRepresentativeProjection (C.cutoff c) (Q.cutoff (cutoffIndex c))
  cutoff_value : ∀ c r x, x ∈ (Q.cutoff (cutoffIndex c)).domain r →
    (C.cutoff c).value ((cutoff c).representative r) x =
      (Q.cutoff (cutoffIndex c)).value r x

namespace PacketRepresentativeProjection

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b}

end PacketRepresentativeProjection

end Hilbert16.Blueprint
