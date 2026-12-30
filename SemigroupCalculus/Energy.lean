/- Copyright 2026 Bo Zhou. Licensed under Apache-2.0. -/
module
public import MarkovProcess.Semigroup.Generator
public import Mathlib.Analysis.InnerProductSpace.Calculus

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace SemigroupCalculus.Energy
open MarkovProcess.Semigroup
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (S T:StronglyContinuousContractionSemigroup H)
set_option maxHeartbeats 600000

def orbit (a:ℝ)(x:S.generatorDomain)(r:ℝ):H :=
  S (a*r).toNNReal x
def vel (a:ℝ)(x:S.generatorDomain)(r:ℝ):H :=
  S (a*r).toNNReal (S.generator x)

/-- Time-scaled integration of the actual generator quadratic form. -/
def energy (a:ℝ)(x:S.generatorDomain)(r:ℝ):ℝ :=
  -a*⟪vel S a x r,orbit S a x r⟫

theorem continuous_orbit (a:ℝ)(x:S.generatorDomain):Continuous (orbit S a x) :=
  (S.continuous_operator_toNNReal x).comp (continuous_const.mul continuous_id)
theorem continuous_vel (a:ℝ)(x:S.generatorDomain):Continuous (vel S a x) :=
  (S.continuous_operator_toNNReal (S.generator x)).comp (continuous_const.mul continuous_id)
theorem continuous_energy (a:ℝ)(x:S.generatorDomain):Continuous (energy S a x) :=
  continuous_const.mul ((continuous_vel S a x).inner (continuous_orbit S a x))
theorem deriv_orbit {a r:ℝ}(ha:0<a)(hr:0<r)(x:S.generatorDomain):
    HasDerivAt (orbit S a x) (a • vel S a x r) r := by
  have hd:=S.hasDerivAt_operator_toNNReal x (mul_pos ha hr)
  have h:HasDerivAt (fun s:ℝ=>a*s) a r:=by
    simpa using (hasDerivAt_id r).const_mul a
  change HasDerivAt (fun s:ℝ => S (a*s).toNNReal x) (a • S (a*r).toNNReal (S.generator x)) r
  exact hd.scomp r h
theorem deriv_sq {a r:ℝ}(ha:0<a)(hr:0<r)(x:S.generatorDomain):
    HasDerivAt (fun r=>‖orbit S a x r‖^2) (-2*energy S a x r) r:=by
  have h:=deriv_orbit S ha hr x
  have h':HasDerivAt (fun r=>⟪orbit S a x r,orbit S a x r⟫)
    (⟪orbit S a x r,a • vel S a x r⟫+⟪a • vel S a x r,orbit S a x r⟫) r:=h.inner ℝ h
  simp only [real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_right] at h'
  convert h' using 1
  unfold energy
  rw [real_inner_comm (orbit S a x r) (vel S a x r)]
  ring

/-- Exact integrated dissipation identity, proved on the actual generator
domain and with no regularity premise at the time endpoints. -/
theorem energy_identity {a t:ℝ}(ha:0<a)(ht:0≤t)(x:S.generatorDomain):
    2*(∫ r in (0:ℝ)..t,energy S a x r)=‖(x:H)‖^2-‖orbit S a x t‖^2 := by
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((continuous_orbit S a x).norm.pow 2).continuousOn
    (fun r hr=>deriv_sq S ha hr.1 x)
    (((continuous_energy S a x).const_mul (-2)).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at he
  have h₀:orbit S a x 0=(x:H):=by simp [orbit]
  change -2*(∫ r in (0:ℝ)..t,energy S a x r)=‖orbit S a x t‖^2-‖orbit S a x 0‖^2 at he
  rw [h₀] at he
  linarith

theorem energy_integral {a t:ℝ}(ha:0<a)(ht:0≤t)(x:S.generatorDomain):
    (∫ r in (0:ℝ)..t,energy S a x r)≤‖(x:H)‖^2/2 := by
  linarith [energy_identity S ha ht x,sq_nonneg ‖orbit S a x t‖]

def bridge (a t:ℝ)(x:S.generatorDomain)(y:T.generatorDomain)(r:ℝ):ℝ :=
  ⟪orbit S a x (t-r),orbit T a y r⟫
def bridgeDeriv (a t:ℝ)(x:S.generatorDomain)(y:T.generatorDomain)(r:ℝ):ℝ :=
  -a*⟪vel S a x (t-r),orbit T a y r⟫+a*⟪orbit S a x (t-r),vel T a y r⟫

theorem continuous_bridge (a t:ℝ)(x:S.generatorDomain)(y:T.generatorDomain):
    Continuous (bridge S T a t x y) :=
  ((continuous_orbit S a x).comp (continuous_const.sub continuous_id)).inner (continuous_orbit T a y)
theorem continuous_bridgeDeriv (a t:ℝ)(x:S.generatorDomain)(y:T.generatorDomain):
    Continuous (bridgeDeriv S T a t x y) :=
  (continuous_const.mul (((continuous_vel S a x).comp
     (continuous_const.sub continuous_id)).inner (continuous_orbit T a y))).add
  (continuous_const.mul (((continuous_orbit S a x).comp
     (continuous_const.sub continuous_id)).inner (continuous_vel T a y)))

theorem deriv_bridge {a t r:ℝ}(ha:0<a)(hr:r∈Ioo (0:ℝ) t)
    (x:S.generatorDomain)(y:T.generatorDomain):
    HasDerivAt (bridge S T a t x y) (bridgeDeriv S T a t x y r) r :=by
  have h₀:=deriv_orbit S ha (sub_pos.mpr hr.2) x
  have h₁:=deriv_orbit T ha hr.1 y
  have h₂:HasDerivAt (fun s:ℝ=>t-s) (-1) r:=by
    exact (hasDerivAt_id r).const_sub t
  have h₃ := (h₀.scomp r h₂).inner ℝ h₁
  simp only [Function.comp_def,smul_smul,real_inner_smul_left,real_inner_smul_right] at h₃
  unfold bridgeDeriv bridge
  convert h₃ using 1 <;> ring

theorem bridge_identity {a t:ℝ}(ha:0<a)(ht:0≤t)(x:S.generatorDomain)(y:T.generatorDomain):
    (∫ r in (0:ℝ)..t,bridgeDeriv S T a t x y r)=
      ⟪(x:H),orbit T a y t⟫-⟪orbit S a x t,(y:H)⟫:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (continuous_bridge S T a t x y).continuousOn (fun _ hr=>deriv_bridge S T ha hr x y)
    ((continuous_bridgeDeriv S T a t x y).intervalIntegrable _ _)]
  simp [bridge,orbit]

/-- Comparison integrated against continuous energy controls. No measurable
selection of surface traces along time is required. -/
theorem compare_integrated {a t K Z L:ℝ}(ha:0<a)(ht:0≤t)(hK:0≤K)(hZ:0<Z)
    (x:S.generatorDomain)(y:T.generatorDomain)
    (h:∀ r∈Ioo (0:ℝ) t,|bridgeDeriv S T a t x y r|≤
      K*(Z*L^2+(energy S a x (t-r)+energy T a y r)/2)):
    |⟪(x:H),orbit T a y t⟫-⟪orbit S a x t,(y:H)⟫|≤
      K*(Z*(t*L^2)+(‖(x:H)‖^2+‖(y:H)‖^2)/4):=by
  have hc:Continuous (fun r:ℝ=>K*(Z*L^2+
      (energy S a x (t-r)+energy T a y r)/2)) := by
    exact continuous_const.mul (continuous_const.add
      ((((continuous_energy S a x).comp (continuous_const.sub continuous_id)).add
      (continuous_energy T a y)).div_const 2))
  have he₀:IntervalIntegrable (fun r:ℝ=>energy S a x (t-r)) volume 0 t:=
    ((continuous_energy S a x).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t
  have he₁:IntervalIntegrable (energy T a y) volume 0 t:=(continuous_energy T a y).intervalIntegrable _ _
  rw [←bridge_identity S T ha ht x y,←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
  have hm: (∫ r in (0:ℝ)..t,‖bridgeDeriv S T a t x y r‖)≤
      ∫ r in (0:ℝ)..t,K*(Z*L^2+(energy S a x (t-r)+energy T a y r)/2):=by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht
      ((continuous_bridgeDeriv S T a t x y).norm.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro r hr
    simpa only [Real.norm_eq_abs] using h r hr
  apply hm.trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _)
    ((he₀.add he₁).div_const 2),intervalIntegral.integral_const,
    intervalIntegral.integral_div,intervalIntegral.integral_add he₀ he₁,
    intervalIntegral.integral_comp_sub_left]
  simp only [sub_self,sub_zero,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hK
  linarith [energy_integral S ha ht x,energy_integral T ha ht y]

end SemigroupCalculus.Energy
end

