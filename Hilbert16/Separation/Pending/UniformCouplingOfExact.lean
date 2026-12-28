import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# Members of an exact family are restrictions of the family coupling
On a controlled family of selected histories whose states are exactly its members, a family-level
coupling and quantitative control restrict to every member: the member's selected prefix is the
coupling restricted to its index, on its own state. Its far threshold, packet threshold, packets
and constants are the family's.
Source: 03-separation.tex:78–112,270–294,1211–1287,1335–1354.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Proof outline. Restrict the family coupling to the one-member subfamily at `q`: the bounds are
`G.bounds.onSubfamily (fun _ : Unit => q)` (the packet threshold is unchanged), the packets are
`fun _ sign => G.packet q sign`, the constants are the family's; restrict the control field by
field, reading every member clause at `q`, and restrict the inner proxies index by index. Move both
along the exact state equation at `q` (an equation of `PacketPathState`s) to a `SelectedCoupledPrefix`
with `history := S.history q`; the state request is `R`, so `no_later_joins` is `joins`. The
`SelectedCoupledFamily` is these prefixes, and the identity fields of `UniformCoupling` are the
equalities of the copied fields. -/

/-- The member's state of an exact family: the request, the member's test, its evaluation and the
state's bounds `B` (`SelectedHistoryFamily.Exact`).
Source: 03-separation.tex:78–112,1211–1287. -/
private def memberState {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (q : ℕ)
    (B : DifferentiatedPacketBounds (S.family.reindex (fun _ : Unit => q)) (fun _ => S.evaluation q)) :
    PacketPathState C where
  request := R
  family := S.family.reindex (fun _ : Unit => q)
  evaluation := fun _ => S.evaluation q
  bounds := B

/-- The coupling of an exact family restricted to one member: the bounds are the family bounds
on the one-member subfamily, the packets are the member's, and the source budget and constants
are the family's.
Source: 03-separation.tex:78–112,270–294,1211–1287. -/
private def coupledRestrict {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : ControlledHistoryFamily D R}
    (G : CoupledFamily S.family S.evaluation p ell) (q : ℕ) :
    CoupledFamily (S.family.reindex (fun _ : Unit => q)) (fun _ => S.evaluation q) p ell where
  bounds := G.bounds.onSubfamily (fun _ : Unit => q)
  packet := fun _ sign => G.packet q sign
  sourceCount := G.sourceCount
  sourcePrecision := G.sourcePrecision
  sourcePrecision_positive := G.sourcePrecision_positive
  commonBound := G.commonBound
  commonBound_positive := G.commonBound_positive
  source_count := fun _ sign => G.source_count q sign
  source_precision := fun _ sign i => G.source_precision q sign i
  source_prefactor := fun _ sign i => G.source_prefactor q sign i
  source_cost := fun _ sign i => G.source_cost q sign i
  join_precision := fun _ sign => G.join_precision q sign
  join_constant := fun _ sign => G.join_constant q sign

/-- A far threshold of the family coupling restricted to one member: the same threshold, whose
expressions and readiness clauses are read on that member's test.
Source: 03-separation.tex:78–112,1211–1287. -/
private def farRestrict {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : ControlledHistoryFamily D R}
    {G : CoupledFamily S.family S.evaluation p ell} (Fr : CoupledFarThreshold G) (q : ℕ) :
    CoupledFarThreshold (coupledRestrict G q) where
  threshold := Fr.threshold
  expressions := Fr.expressions
  packet_ready := fun _ => Fr.packet_ready q

/-- The raw growth of the family coupling restricted to one member: the same constants and threshold,
every clause read on that member.
Source: 03-separation.tex:78–112,435–500,1211–1287. -/
private def growthRestrict {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : ControlledHistoryFamily D R}
    {G : CoupledFamily S.family S.evaluation p ell} (Gr : CoupledGrowth G) (q : ℕ) :
    CoupledGrowth (coupledRestrict G q) where
  constant := Gr.constant
  constant_positive := Gr.constant_positive
  backstep := Gr.backstep
  backstep_nonnegative := Gr.backstep_nonnegative
  threshold := Gr.threshold
  threshold_expressions := Gr.threshold_expressions
  source_ready := fun _ => Gr.source_ready q
  growth := fun _ => Gr.growth q
  side_growth := fun _ => Gr.side_growth q
  safe_columns := fun _ => Gr.safe_columns q

/-- The source envelope of the family coupling restricted to one member.
Source: 03-separation.tex:78–112,769–777,1211–1287,1357–1374. -/
private def envelopeRestrict {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : ControlledHistoryFamily D R}
    {G : CoupledFamily S.family S.evaluation p ell} (Env : CoupledSourceEnvelope G) (q : ℕ) :
    CoupledSourceEnvelope (coupledRestrict G q) where
  far := farRestrict Env.far q
  costConstant := Env.costConstant
  costConstant_positive := Env.costConstant_positive
  amplitude := Env.amplitude
  amplitude_positive := Env.amplitude_positive
  double_exponential := fun _ => Env.double_exponential q
  spare_cost := fun _ => Env.spare_cost q

/-- The quantitative control of the family coupling restricted to one member: every field is the
member's copy (far threshold, request clauses, geometry and room constants, overlaps, cutoff
losses, comparisons); the forward readiness of the one-member family is the family's common
onset at that member, and the inner proxies are restricted index by index, keeping their own
far threshold.
Source: 03-separation.tex:91–112,270–294,1211–1287,1335–1354. -/
private def controlRestrict {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : ControlledHistoryFamily D R}
    {G : CoupledFamily S.family S.evaluation p ell} (Q : CoupledQuantitativeControl G)
    (q : ℕ) : CoupledQuantitativeControl (coupledRestrict G q) where
  far := farRestrict Q.far q
  raw_labels := Q.raw_labels
  retained_joins := Q.retained_joins
  normalizations := Q.normalizations
  zeroth := Q.zeroth
  first := Q.first
  polylogPower := Q.polylogPower
  bufferPower := Q.bufferPower
  polylog_bound := fun _ => Q.polylog_bound q
  buffer_bound := fun _ => Q.buffer_bound q
  sideWeight := Q.sideWeight
  side_weight_bound := fun _ => Q.side_weight_bound q
  leading_buffer := fun _ => Q.leading_buffer q
  epsilon := Q.epsilon
  epsilon_positive := Q.epsilon_positive
  epsilon_fixed := fun _ => Q.epsilon_fixed q
  second_order := fun _ => Q.second_order q
  taylor_order := Q.taylor_order
  widthPower := Q.widthPower
  room_widths := fun _ => Q.room_widths q
  marginConstant := Q.marginConstant
  marginConstant_positive := Q.marginConstant_positive
  side_margin := fun _ => Q.side_margin q
  collar_upper := fun hp _ => Q.collar_upper hp q
  collar_window := Q.collar_window
  domains_open := fun _ => Q.domains_open q
  value_overlap := fun _ => Q.value_overlap q
  rate_overlap := fun _ => Q.rate_overlap q
  central_overlap := fun hp _ => Q.central_overlap hp q
  source_owned := fun _ => Q.source_owned q
  cutoffLoss := Q.cutoffLoss
  join_cutoff_smooth := fun _ => Q.join_cutoff_smooth q
  join_cutoff_loss := fun _ => Q.join_cutoff_loss q
  clock_comparison := Q.clock_comparison
  gap_comparisons := Q.gap_comparisons
  forward_ready := fun hp H hH => by
    obtain ⟨T, hT⟩ := Q.forward_ready hp H hH
    exact ⟨T, fun _ => hT q⟩
  inner_proxies := fun hp => by
    obtain ⟨far, offset, hoffset, position, error, scale, logarithm, hscale, hlog, hlift,
      hscale_approx, hlog_approx⟩ := Q.inner_proxies hp
    exact {
      far := farRestrict far q,
      offset := offset,
      offset_nonnegative := hoffset,
      position := position,
      error := error,
      scale := fun _ => scale q,
      logarithm := fun _ => logarithm q,
      scale_holomorphic := fun _ => hscale q,
      logarithm_holomorphic := fun _ => hlog q,
      lifted_identity := fun _ => hlift q,
      scale_approximation := fun _ => hscale_approx q,
      logarithm_approximation := fun _ => hlog_approx q }

/-- The selected prefix of one member: the restricted coupling and control on the member's exact
state, whose history is the member's, together with the equalities of the copied fields.
Source: 03-separation.tex:78–112,270–294,1211–1287. -/
private theorem exists_member {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : ControlledHistoryFamily D R} (hexact : S.Exact)
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (hj : ∀ j ∈ R.retainedJoins, j < p) (q : ℕ) :
    ∃ M : SelectedCoupledPrefix D.pathSupply p ell,
      M.history = S.history q ∧
      (D.pathSupply.state M.history).request = R ∧
      HEq M.test (S.family.test q) ∧
      (M.evaluation ()).lift = (S.evaluation q).lift ∧
      M.control.far.threshold = Q.far.threshold ∧
      M.coupled.bounds.threshold = G.bounds.threshold ∧
      (∀ sign, (M.coupled.packet () sign).value = (G.packet q sign).value) ∧
      (∀ sign, (M.coupled.packet () sign).sourceCount ≤ G.sourceCount) ∧
      (∀ sign i, G.sourcePrecision ≤ ((M.coupled.packet () sign).source i).precision) ∧
      (∀ sign i, ((M.coupled.packet () sign).source i).prefactor ≤ G.commonBound) ∧
      (∀ sign i, G.sourcePrecision ≤ ((M.coupled.packet () sign).source i).costLower) ∧
      (∀ sign, G.sourcePrecision ≤ (M.coupled.packet () sign).joinPrecision) ∧
      (∀ sign, (M.coupled.packet () sign).joinConstant ≤ G.commonBound) ∧
      M.coupled.commonBound = G.commonBound ∧ M.coupled.sourcePrecision = G.sourcePrecision ∧
      M.coupled.sourceCount = G.sourceCount ∧ M.coupled.bounds.constant = G.bounds.constant ∧
      (D.pathSupply.state M.history).family.commonBound = S.family.commonBound ∧
      M.control.polylogPower = Q.polylogPower ∧ M.control.bufferPower = Q.bufferPower ∧
      (∀ Gr : CoupledGrowth G, ∃ Gr' : CoupledGrowth M.coupled,
        Gr'.constant = Gr.constant ∧ Gr'.backstep = Gr.backstep ∧ Gr'.threshold = Gr.threshold) ∧
      (∀ Env : CoupledSourceEnvelope G, ∃ Env' : CoupledSourceEnvelope M.coupled,
        Env'.costConstant = Env.costConstant ∧ Env'.amplitude = Env.amplitude ∧
          Env'.far.threshold = Env.far.threshold) := by
  obtain ⟨B, hB⟩ := hexact q
  have core : ∀ st : PacketPathState C, st = memberState S q B →
      ∃ cp : CoupledFamily st.family st.evaluation p ell,
        ∃ ctl : CoupledQuantitativeControl cp,
          st.request = R ∧
          HEq (st.family.test ()) (S.family.test q) ∧
          (st.evaluation ()).lift = (S.evaluation q).lift ∧
          ctl.far.threshold = Q.far.threshold ∧
          cp.bounds.threshold = G.bounds.threshold ∧
          (∀ sign, (cp.packet () sign).value = (G.packet q sign).value) ∧
          (∀ sign, (cp.packet () sign).sourceCount ≤ G.sourceCount) ∧
          (∀ sign i, G.sourcePrecision ≤ ((cp.packet () sign).source i).precision) ∧
          (∀ sign i, ((cp.packet () sign).source i).prefactor ≤ G.commonBound) ∧
          (∀ sign i, G.sourcePrecision ≤ ((cp.packet () sign).source i).costLower) ∧
          (∀ sign, G.sourcePrecision ≤ (cp.packet () sign).joinPrecision) ∧
          (∀ sign, (cp.packet () sign).joinConstant ≤ G.commonBound) ∧
          cp.commonBound = G.commonBound ∧ cp.sourcePrecision = G.sourcePrecision ∧
          cp.sourceCount = G.sourceCount ∧ cp.bounds.constant = G.bounds.constant ∧
          st.family.commonBound = S.family.commonBound ∧
          ctl.polylogPower = Q.polylogPower ∧ ctl.bufferPower = Q.bufferPower ∧
          (∀ Gr : CoupledGrowth G, ∃ Gr' : CoupledGrowth cp,
            Gr'.constant = Gr.constant ∧ Gr'.backstep = Gr.backstep ∧
              Gr'.threshold = Gr.threshold) ∧
          (∀ Env : CoupledSourceEnvelope G, ∃ Env' : CoupledSourceEnvelope cp,
            Env'.costConstant = Env.costConstant ∧ Env'.amplitude = Env.amplitude ∧
              Env'.far.threshold = Env.far.threshold) ∧
          ∀ j ∈ st.request.retainedJoins, j < p := by
    intro st hst
    subst hst
    refine ⟨coupledRestrict G q, controlRestrict Q q, rfl, HEq.rfl, rfl, rfl, rfl, fun _ => rfl,
      fun sign => G.source_count q sign, fun sign i => G.source_precision q sign i,
      fun sign i => G.source_prefactor q sign i, fun sign i => G.source_cost q sign i,
      fun sign => G.join_precision q sign, fun sign => G.join_constant q sign,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun Gr => ⟨growthRestrict Gr q, rfl, rfl, rfl⟩,
      fun Env => ⟨envelopeRestrict Env q, rfl, rfl, rfl⟩, hj⟩
  obtain ⟨cp, ctl, hreq, htest, hlift, hfar, hthr, hval, hsc, hsp, hpf, hcost, hjp, hjc,
      hcb, hspe, hsce, hbc, hfcb, hpoly, hbuf, hgrowth, henv, hnlj⟩ :=
    core (D.pathSupply.state (S.history q)) hB
  refine ⟨{ history := S.history q, coupled := cp, control := ctl, no_later_joins := hnlj },
    rfl, hreq, htest, hlift, hfar, hthr, hval, hsc, hsp, hpf, hcost, hjp, hjc,
    hcb, hspe, hsce, hbc, hfcb, hpoly, hbuf, hgrowth, henv⟩

/-- A family coupling and control on an exact controlled family give a uniform coupling whose
members are its restrictions, with that coupling and the control's far threshold.
Source: 03-separation.tex:78–112,270–294,1211–1287,1335–1354. -/
theorem exists_uniform_coupling_of_exact_far {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} (S : ControlledHistoryFamily D R) (exact : S.Exact)
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (joins : ∀ j ∈ R.retainedJoins, j < p) :
    ∃ P : UniformCoupling S p ell, P.coupled = G ∧
      P.control.far.threshold = Q.far.threshold := by
  choose M hhist hreq htest hlift hfar hthr hval hsc hsp hpf hcost hjp hjc
    hcb hspe hsce hbc hfcb hpoly hbuf hgrowth henv using
    fun q => exists_member exact G Q joins q
  refine ⟨
    { coupled := G,
      control := Q,
      selection :=
        { selected := M,
          request := fun q => hreq q,
          tests := fun q => htest q,
          values := fun q sign => hval q sign,
          lifts := fun q => hlift q },
      history := fun q => hhist q,
      far := fun q => hfar q,
      threshold := fun q => hthr q,
      source_count := fun q sign => hsc q sign,
      source_precision := fun q sign i => hsp q sign i,
      source_prefactor := fun q sign i => hpf q sign i,
      source_cost := fun q sign i => hcost q sign i,
      join_precision := fun q sign => hjp q sign,
      join_constant := fun q sign => hjc q sign,
      common_bound := hcb,
      source_precision_eq := hspe,
      source_count_eq := hsce,
      bounds_constant := hbc,
      family_common_bound := hfcb,
      control_polylog := hpoly,
      control_buffer := hbuf,
      growth_restrict := fun Gr q => hgrowth q Gr,
      envelope_restrict := fun Env q => henv q Env },
    rfl, rfl⟩

/-- A family coupling and control on an exact controlled family give a uniform coupling whose
members are its restrictions.
Source: 03-separation.tex:78–112,270–294,1211–1287,1335–1354. -/
theorem exists_uniform_coupling_of_exact {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} (S : ControlledHistoryFamily D R) (exact : S.Exact)
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (joins : ∀ j ∈ R.retainedJoins, j < p) :
    ∃ P : UniformCoupling S p ell, P.coupled = G :=
  let ⟨P, hcoupled, _⟩ := exists_uniform_coupling_of_exact_far S exact G Q joins
  ⟨P, hcoupled⟩
end Hilbert16.Separation
