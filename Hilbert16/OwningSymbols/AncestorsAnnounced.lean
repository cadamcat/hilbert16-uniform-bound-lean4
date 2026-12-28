import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Announced prefixes of later requests -/

set_option autoImplicit false

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The restriction of a deeper label to the band entering a held join. -/
def enteringPrefix (j : Fin m) (l : PacketLabel m) (deeper : j.val + 1 < l.1.val) :
    PacketLabel m :=
  ⟨⟨j.val + 1, deeper.trans l.1.isLt⟩, fun i => l.2 ⟨i.val, i.isLt.trans deeper⟩⟩

/-- Each new main item deeper than a held join's entering band has its
signed entering prefix in the old request. Source: 03-separation.tex:132–147,1207–1255;
04-calculus.tex:141–158,280–304. -/
def AncestorsAnnounced (R Q : PacketRequest m n k b) : Prop :=
  ∀ j ∈ R.retainedJoins,
    (∀ x ∈ Q.labels, x ∉ R.labels → ∀ deeper : j.val + 1 < x.2.1.val,
      (x.1, enteringPrefix j x.2 deeper) ∈ R.labels) ∧
    (∀ u ∈ Q.domainUses, u ∉ R.domainUses → u.backgroundNode = none →
      ∀ deeper : j.val + 1 < u.label.1.val,
        (u.sign, enteringPrefix j u.label deeper) ∈ R.labels) ∧
    (∀ t ∈ Q.transitions, t ∉ R.transitions → ∀ deeper : j.val + 1 < t.band.val,
      (t.sign, enteringPrefix j ⟨t.band.castSucc, t.prefixValues⟩ deeper) ∈ R.labels)

end Hilbert16.OwningSymbols
