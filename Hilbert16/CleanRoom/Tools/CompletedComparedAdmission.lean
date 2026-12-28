import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedReferenceAdmission
import Hilbert16.CleanRoom.Tools.FormulaCommonRoom
import Hilbert16.CleanRoom.Tools.FreshPrimitiveStore
import Hilbert16.CleanRoom.Tools.RegimeIndependentAdmissibility
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Width and correction admission on corresponding calculated fields -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

variable {Tag Tag' : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {Z : Fin (d+1) → RealPacketField Tag' G N c}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A positive admitted expression has the same two ordinary limiting
coefficients on a corresponding field list with the same actual
completed reference sequence. Its full new formula calculation is
admitted and positive. -/
theorem compared_formula (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (calculus : Packages.FormulaPacketClosure source) (common : Stage.CommonAlong Y Z)
    (W : PacketRegimeWitness (Y 0).core) {s : ℕ → ℕ} (hs : StrictMono s) (points : B'.point = W.point ∘ s)
    (f : PacketFormula (d+1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive) :
    ∃ (adm' : Stage.wellFormed Z B' f) (ok' : (H'.packet f).isSome)
      (pos' : ((H'.packet f).get ok').Positive),
      Nonempty (OrdinaryPacketLimit ((H'.packet f).get ok')) ∧
      ∀ sign, (((H.packet f).get ok).core.tree.array sign).coeff 0 =
        (((H'.packet f).get ok').core.tree.array sign).coeff 0 := by
  have shared := common.anchor_ball W B' points
  obtain ⟨adm',ok',pos',_,⟨L'⟩⟩ := H.store_on_common_room H' calculus W hs points shared f adm ok pos
  obtain ⟨ok₀,result,pay⟩ := (calculus.1 H.endpoint).1 f adm
  obtain ⟨_,⟨L⟩⟩ := pay pos
  have actualResult : Result (fun i => (Y i).core) B (H.value f) ((H.packet f).get ok₀) := result
  let old := actualResult.reanchor W
  let new := H'.packet_result f (show H'.packet f = some ((H'.packet f).get ok') from (Option.some_get ok').symm)
  obtain ⟨r₁,hr₁,left⟩ := old.uniform_on_anchors L
  obtain ⟨r₂,hr₂,right⟩ := new.uniform_on_anchors L'
  obtain ⟨r,hr,room⟩ := shared
  have lim : L.value =ᶠ[𝓝 c] L'.value := by
    filter_upwards [Metric.ball_mem_nhds c (lt_min hr (lt_min hr₁ hr₂))] with u hu
    have near := lt_min_iff.mp (Metric.mem_ball.mp hu)
    have both := lt_min_iff.mp near.2
    have leftLim : Tendsto (fun q => H.value f (Fin.append u (packetFreeInput (W.point q)))) atTop (𝓝 (L.value u)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [left ε hε] with q hq
      exact (by simpa only [Real.dist_eq,StageHistory.value] using hq u (Metric.mem_ball.mpr both.1))
    have rightLim : Tendsto (fun q => H'.value f (Fin.append u (packetFreeInput (B'.point q)))) atTop (𝓝 (L'.value u)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [right ε hε] with q hq
      exact (by simpa only [Real.dist_eq] using hq u (Metric.mem_ball.mpr both.2))
    have same : ∀ᶠ q in atTop, H.value f (Fin.append u (packetFreeInput (W.point (s q)))) =
        H'.value f (Fin.append u (packetFreeInput (B'.point q))) := by
      filter_upwards [room] with q compare
      have eq := (PacketFormula.eval_congr_germ (compare u (Metric.mem_ball.mpr near.1)) f).self_of_nhds
      have read : B'.point q = W.point (s q) := congrFun points q
      rw [← read]
      exact eq
    exact tendsto_nhds_unique ((leftLim.comp hs.tendsto_atTop).congr' same) rightLim
  have germ : realCoefficientGerm L.value L.analytic_at = realCoefficientGerm L'.value L'.analytic_at := by
    apply (ComplexOrdinaryGerm.ofFun_eq_iff _ _).mpr
    exact lim.mono fun _ eq => congrArg Complex.ofReal eq
  exact ⟨adm',ok',pos',⟨L'⟩,fun sign => (L.zero_coefficient sign).trans (germ.trans (L'.zero_coefficient sign).symm)⟩

end StageHistory

variable {U V : Endpoint source} {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Regularity of a literal width survives the actual corresponding
calculation at the completed reference coordinates. -/
theorem Width.regular_on_compared (w : StageWidth U) (regular : w.Regular U)
    (calculus : Packages.FormulaPacketClosure source) (ref : U.ComparedFieldsAt V x t)
    (regime : RegimeAt U.field.core x) : ∃ w' : StageWidth V, HEq w' w ∧ w'.Regular V := by
  obtain ⟨Tag',Z,B',H',rfl,_,points,_,common⟩ := ref
  obtain ⟨W,read⟩ := regime
  have same : B'.point = W.point ∘ id := by rw [points,read,Function.comp_id]
  obtain ⟨adm,bound,c,pos,lim⟩ := regular
  obtain ⟨ok,result,pay⟩ := (calculus.1 U).1 w.unit adm
  have positive := result.2.2.2 bound
  obtain ⟨_,⟨L⟩⟩ := pay positive
  obtain ⟨adm',ok',pos',⟨L'⟩,coeff⟩ := U.history.compared_formula H' calculus common W strictMono_id same w.unit adm ok positive
  let new := H'.packet_result w.unit ((Option.some_get ok').symm)
  have oldLim := result.anchor_limit L
  have newLim := new.anchor_limit L'
  have complex : Tendsto (fun a => (U.history.value w.unit (U.anchors.point a) : ℂ)) atTop (𝓝 (c : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp lim
  rw [← coeff true,tendsto_nhds_unique oldLim complex] at newLim
  exact ⟨w,HEq.rfl,adm',new.boundedNear_of_positive pos',c,pos,
    (Complex.continuous_re.continuousAt.tendsto.comp newLim).congr fun a => by rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Correction admission on the corresponding new expression follows
from positivity and equality of both ordinary zero coefficients. -/
theorem Correction.on_compared {d n m k : ℕ} {v : Option (PacketFormula d n m k)}
    (h : Correction U v) (calculus : Packages.FormulaPacketClosure source)
    (ref : U.ComparedFieldsAt V x t) (regime : RegimeAt U.field.core x) : Correction V v := by
  obtain ⟨Tag',Z,B',H',rfl,_,points,_,common⟩ := ref
  obtain ⟨W,read⟩ := regime
  have same : B'.point = W.point ∘ id := by rw [points,read,Function.comp_id]
  cases v with
  | none => trivial
  | some f =>
    obtain ⟨g,eq,adm,ok,pos,coeff⟩ := h
    obtain ⟨adm',ok',pos',_,eqCoeff⟩ := U.history.compared_formula H' calculus common W strictMono_id same g adm ok pos
    exact ⟨g,eq,adm',ok',pos',fun sign => (eqCoeff sign).symm.trans (coeff sign)⟩

#print axioms StageHistory.compared_formula
#print axioms Width.regular_on_compared
#print axioms Correction.on_compared

end Hilbert16.CleanRoom
