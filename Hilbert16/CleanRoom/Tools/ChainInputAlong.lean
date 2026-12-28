import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # A member read through the chain of a lift and a smaller block

A member of the composed family replays the continuation on a realization and
then follows a member of the smaller family. Three comparisons hold along the
admitted regimes: the realization of the smaller start replays the continuation,
the start of the smaller block replays the lift and its prefix, and the start of
the lift replays the prefix. The first two compose along the regimes of the
realization of the smaller start, and the readings of the smaller member at its
final regimes are, on subsequences, regimes of the end of the lift, along which
the third one holds. So along every regime of the final chart, the member reads
the original chart as the prefix reads the lift's reading of the smaller member.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,233–269,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Along every regime of the final chart of a member of the smaller family, the
continuation replayed on the realization, read back through the two block starts,
reads the original chart as the prefix reads the lift's reading of the smaller
member. -/
theorem Segment.chain_input_along {X W' U' D X' J I' J₁ K E : Endpoint source}
    (C : Segment X X W') (plainC : C.retention = Retention.identity X)
    (VV : Segment W' U' D) (hitsV : VV.Hits)
    {q₁ : Retention X X'} (later₁ : X'.Earlier U')
    (mapsC : VV.retention.AlongFree fun z =>
      q₁.project (X'.inputAt U' later₁ z) = X.inputAt W' C.earlier (VV.retention.project z))
    {BD : Retention D I'} {q₂ : Retention X' J} (laterD : X'.Earlier D) (later₂ : J.Earlier I')
    (mapsB : BD.AlongFree fun z => q₂.project (J.inputAt I' later₂ z) = X'.inputAt D laterD (BD.project z))
    {p : Retention J J₁} {out : Retention I' K} (new : J₁.Earlier K)
    (mapsA : out.AlongFree fun z => p.project (J₁.inputAt K new z) = J.inputAt I' later₂ (out.project z))
    (matchOut : out.MatchesAlongFree) (through : BD.AdmitsThrough out)
    (matchG : (BD.compose out).MatchesAlongFree)
    (C' : Segment D K E) (hitsC' : C'.Hits)
    (proj : ∀ z : Space (K.n + K.k), C'.retention.project z = (BD.compose out).project z) :
    ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      q₁.project (q₂.project (p.project (J₁.inputAt K new (C'.atStart (W.point a))))) =
        C.input (VV.input (C'.input (W.point a))) := by
  have mapsAB := Retention.AlongFree.compose mapsB mapsA matchOut through
  have admG (x : Space (E.n + E.k)) (hx : x ∈ E.field.core.realDomain) :
      (BD.compose out).FreeAdmitted (C'.atStart x) := by
    have h : C'.retention.project (C'.atStart x) ∈ D.field.core.realDomain := hitsC'.inside hx
    rw [proj] at h
    exact ((D.field.core.real_domain_product _).mp h).2
  have admV (y : Space (D.n + D.k)) (hy : y ∈ D.field.core.realDomain) :
      VV.retention.FreeAdmitted (U'.inputAt D VV.earlier y) :=
    ((W'.field.core.real_domain_product _).mp (hitsV.inside hy)).2
  intro W
  have stepAB := mapsAB.on_earlier C'.earlier W
  apply eventually_of_subseq
  intro φ hφ
  let W₁ := reindex W φ hφ
  obtain ⟨s, hs, VK, hVK⟩ := C'.earlier.regime_pullback W₁
  have pointK (c : ℕ) : VK.point c = C'.atStart (W.point (φ (s c))) := congrFun hVK c
  have nearG : ∀ᶠ a in atTop, (BD.compose out).project (VK.point a) ∈ D.field.core.realDomain ∧
      ∀ᶠ x in 𝓝 (VK.point a), x ∈ K.field.core.realDomain ∧
        (BD.compose out).project x ∈ D.field.core.realDomain ∧
        K.input x = D.input ((BD.compose out).project x) ∧ (BD.compose out).matchesAt x := by
    filter_upwards [matchG VK] with a ha
    have adm : (BD.compose out).FreeAdmitted (VK.point a) := by
      rw [pointK]
      exact admG _ (W.admissible _)
    have h := ha adm
    exact ⟨h.self_of_nhds.2.1, h⟩
  obtain ⟨s', hs', VD, hVD⟩ := Retention.projected_regime_of VK nearG
  have pointD (c : ℕ) : VD.point c = C'.input (W.point (φ (s (s' c)))) := by
    have h := congrFun hVD c
    simp only [Function.comp_apply] at h
    rw [h, pointK]
    change (BD.compose out).project _ = C'.retention.project _
    rw [proj]
  have stepC := mapsC.on_earlier VV.earlier VD
  refine ⟨s ∘ s', ?_⟩
  have hψ : StrictMono (φ ∘ (s ∘ s')) := hφ.comp (hs.comp hs')
  filter_upwards [hψ.tendsto_atTop.eventually stepAB, stepC] with a hab hc
  simp only [Function.comp_apply] at hab
  have x_in : W.point (φ (s (s' a))) ∈ E.field.core.realDomain := W.admissible _
  obtain ⟨ha, hb⟩ := (hab (admG _ x_in)).self_of_nhds
  have y_in : VD.point a ∈ D.field.core.realDomain := by
    rw [pointD]
    exact hitsC'.inside x_in
  have hc' := (hc (admV _ y_in)).self_of_nhds
  rw [pointD] at hc'
  simp only [Function.comp_apply]
  change q₁.project (q₂.project (p.project (J₁.inputAt K new (K.inputAt E C'.earlier (W.point (φ (s (s' a)))))))) = _
  rw [ha, hb]
  have read : BD.project (out.project (K.inputAt E C'.earlier (W.point (φ (s (s' a)))))) =
      C'.input (W.point (φ (s (s' a)))) := by
    change (BD.project ∘ out.project) _ = C'.retention.project _
    rw [← Retention.compose_project, proj]
    rfl
  rw [read, Endpoint.inputAt_trans later₁ VV.earlier, Function.comp_apply, hc']
  change _ = C.retention.project (X.inputAt W' C.earlier (VV.retention.project (U'.inputAt D VV.earlier _)))
  rw [plainC, Retention.identity_project]

#print axioms Segment.chain_input_along

end Hilbert16.CleanRoom
