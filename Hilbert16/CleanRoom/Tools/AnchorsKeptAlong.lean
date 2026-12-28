import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
/-! # Anchors carried along a subsequence

The input map of an earlier stage carries the later anchors to the earlier ones
along a subsequence of the later indices. A family reads its charts only along
its clock, so this is the form in which its start reads a later stage.
Source: `05-elimination.tex:35–58,41–44,636–656`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

/-- The input map of an earlier stage carries the later anchors to the earlier
ones along the later indices `σ a`, for all large `a`. -/
def AnchorsKeptAlong (D E : Endpoint source) (h : D.Earlier E) (σ : ℕ → ℕ) : Prop :=
  ∀ᶠ a in atTop, D.inputAt E h (E.anchors.point (σ a)) = D.anchors.point (D.indexAt E h (σ a))

/-- Anchors kept at all large indices are kept along every cofinal subsequence. -/
theorem AnchorsKept.along {D E : Endpoint source} {h : D.Earlier E} (kept : D.AnchorsKept E h)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : D.AnchorsKeptAlong E h σ :=
  hσ.eventually kept

/-- Anchors kept along a subsequence are kept along every cofinal subsequence of it. -/
theorem AnchorsKeptAlong.comp {D E : Endpoint source} {h : D.Earlier E} {σ : ℕ → ℕ}
    (kept : D.AnchorsKeptAlong E h σ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    D.AnchorsKeptAlong E h (σ ∘ u) :=
  hu.eventually kept

/-- Anchors kept along the identity are kept. -/
theorem AnchorsKeptAlong.id {D E : Endpoint source} {h : D.Earlier E}
    (kept : D.AnchorsKeptAlong E h id) : D.AnchorsKept E h :=
  kept

/-- Along two subsequences with the same values eventually. -/
theorem AnchorsKeptAlong.congr {D E : Endpoint source} {h : D.Earlier E} {σ τ : ℕ → ℕ}
    (kept : D.AnchorsKeptAlong E h σ) (eq : ∀ᶠ a in atTop, σ a = τ a) : D.AnchorsKeptAlong E h τ := by
  filter_upwards [kept, eq] with a ka ea
  rw [← ea]
  exact ka

/-- The subsequence of a clock which runs through the indices of a later stage
is determined by the clock. -/
theorem clock_factor_unique {D E : Endpoint source} {h : D.Earlier E} {t v v' : ℕ → ℕ}
    (hv : t = D.indexAt E h ∘ v) (hv' : t = D.indexAt E h ∘ v') : v = v' :=
  funext fun a => (indexAt_strictMono h).injective (congrFun (hv.symm.trans hv') a)

/-- Anchors kept at all large indices are kept along the subsequence of every
clock through the later stage. -/
theorem AnchorsKept.along_clock {D E : Endpoint source} {h : D.Earlier E} (kept : D.AnchorsKept E h)
    {t v : ℕ → ℕ} (hv : StrictMono v) (ht : t = D.indexAt E h ∘ v) :
    ∀ v' : ℕ → ℕ, t = D.indexAt E h ∘ v' → D.AnchorsKeptAlong E h v' := fun v' hv' => by
  rw [← clock_factor_unique ht hv']
  exact kept.along hv.tendsto_atTop

/-- Anchors kept along a subsequence are kept along the subsequence of a clock
which runs through it. -/
theorem AnchorsKeptAlong.along_clock {D E : Endpoint source} {h : D.Earlier E} {σ : ℕ → ℕ}
    (kept : D.AnchorsKeptAlong E h σ) {t u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (ht : t = D.indexAt E h ∘ (σ ∘ u)) :
    ∀ v' : ℕ → ℕ, t = D.indexAt E h ∘ v' → D.AnchorsKeptAlong E h v' := fun v' hv' => by
  rw [← clock_factor_unique ht hv']
  exact kept.comp hu

end Endpoint

#print axioms Endpoint.AnchorsKept.along
#print axioms Endpoint.AnchorsKept.along_clock
#print axioms Endpoint.AnchorsKeptAlong.along_clock
#print axioms Endpoint.AnchorsKeptAlong.comp
#print axioms Endpoint.AnchorsKeptAlong.congr

end Hilbert16.CleanRoom
