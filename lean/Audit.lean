import FourierBounds

-- Appendix B mathematical theory theorems
#print axioms FourierBounds.phase_shift_single
#print axioms FourierBounds.phase_shift_pair
#print axioms FourierBounds.quantized_envelope_bounds
#print axioms FourierBounds.tilted_pmf_identity
#print axioms FourierBounds.dp_invariant_step
#print axioms FourierBounds.arc_discrete_bounds
#print axioms FourierBounds.cyclic_measure_domination_general
#print axioms FourierBounds.cyclic_measure_domination
#print axioms FourierBounds.radial_grid_measures_dom
#print axioms FourierBounds.abelKernel_circ_avg
#print axioms FourierBounds.abel_midpoint_error
#print axioms FourierBounds.abel_upper_bound
#print axioms FourierBounds.abel_lower_bound
#print axioms FourierBounds.abel_quantized_bounds
#print axioms FourierBounds.besselI0_scaled_upper
#print axioms FourierBounds.besselI0_scaled_lower
#print axioms FourierBounds.cos_pow_sum_zmod
#print axioms FourierBounds.model2_fourier_upper_bound
#print axioms FourierBounds.abelKernel_strictMonoOn
#print axioms FourierBounds.abelKernel_strictAntiOn
#print axioms FourierBounds.abelKernel_eq_abelMax_iff
#print axioms FourierBounds.arcKernel_eq_circ_avg
#print axioms FourierBounds.hypProb_symm
#print axioms FourierBounds.PW_pos

-- Certificate verifier soundness theorems
#print axioms FourierBounds.Cert.verifyPW_sound
#print axioms FourierBounds.Cert.verifyModel2Cert_sound
#print axioms FourierBounds.Cert.verifyCosineBins_sound
#print axioms FourierBounds.Cert.verifyTiltLo_sound
#print axioms FourierBounds.Cert.verifyTiltHi_sound
#print axioms FourierBounds.Cert.verifyCyclic2D_sound
#print axioms FourierBounds.Cert.verifyGaussLower_sound

-- HQC-1 kernel-verified Model 2 and Gaussian tail theorems
#print axioms FourierBounds.HQC1.hqc1_pw_lb
#print axioms FourierBounds.HQC1.hqc1_model2_eta40
#print axioms FourierBounds.HQC1.hqc1_model2_eta100
#print axioms FourierBounds.HQC1.hqc1_model2_eta200
#print axioms FourierBounds.HQC1.hqc1_model2_eta275
#print axioms FourierBounds.HQC1.hqc1_gauss_lb_eta275
