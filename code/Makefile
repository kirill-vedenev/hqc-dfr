CC ?= cc
PYTHON ?= python3

# Strict IEEE-754 compilation (do NOT add -ffast-math)
CFLAGS_STRICT = -O3 -pthread
LDFLAGS = -lm

.PHONY: all fast certified prelim estimates clean

all: fast certified

# Fast verification (~2 minutes total): Tables 2-6, Example 1, Figures 2 & 6-12
fast: prelim estimates

prelim: prelim/eq9
	@echo "=== Running prelim/toy_even_odd.py (Section 3.1: Example 1, Figure 2) ==="
	$(PYTHON) prelim/toy_even_odd.py
	@echo ""
	@echo "=== Running prelim/eq9 (Section 2.3: Table 2) ==="
	./prelim/eq9 1
	./prelim/eq9 3
	./prelim/eq9 5

estimates:
	@echo "=== Running estimates/fourier_estimates.py (Sections 3-4: Tables 3-5, Fig. 8) ==="
	$(PYTHON) estimates/fourier_estimates.py
	@echo ""
	@echo "=== Running estimates/weak_key_estimates.py (Section 5: Table 6, Figs. 10-12) ==="
	$(PYTHON) estimates/weak_key_estimates.py

# Interval-certified C bounds (~10 minutes total): Appendix B.5, Tables 7-9
certified: certified-bounds/fourier_bounds certified-bounds/fourier_bounds_levels
	@echo "=== Running HQC-1 certified bounds (Table 7) ==="
	./certified-bounds/fourier_bounds
	@echo ""
	@echo "=== Running HQC-3 certified bounds (Table 8) ==="
	./certified-bounds/fourier_bounds_levels 3
	@echo ""
	@echo "=== Running HQC-5 certified bounds (Table 9) ==="
	./certified-bounds/fourier_bounds_levels 5

prelim/eq9: prelim/eq9.c
	$(CC) -O2 prelim/eq9.c -o prelim/eq9 $(LDFLAGS)

certified-bounds/fourier_bounds: certified-bounds/fourier_bounds.c
	$(CC) $(CFLAGS_STRICT) certified-bounds/fourier_bounds.c -o certified-bounds/fourier_bounds $(LDFLAGS)

certified-bounds/fourier_bounds_levels: certified-bounds/fourier_bounds_levels.c
	$(CC) $(CFLAGS_STRICT) certified-bounds/fourier_bounds_levels.c -o certified-bounds/fourier_bounds_levels $(LDFLAGS)

clean:
	rm -f prelim/eq9 certified-bounds/fourier_bounds certified-bounds/fourier_bounds_levels
	rm -rf single-block-sim/obj1 single-block-sim/obj3 single-block-sim/obj5
	rm -f single-block-sim/calibgen1 single-block-sim/calibgen3 single-block-sim/calibgen5
	rm -rf estimates/__pycache__ prelim/__pycache__
