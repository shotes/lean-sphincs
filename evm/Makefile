.PHONY: build fmt check test clean

GEAS_VERSION ?= 0.3.3
GEAS         ?= bin/geas-$(GEAS_VERSION)

ifeq ($(GEAS),bin/geas-$(GEAS_VERSION))
GEAS_DEP := $(GEAS)
$(GEAS):
	mkdir -p bin
	env "GOBIN=$(CURDIR)/bin" go install github.com/fjl/geas/cmd/geas@v$(GEAS_VERSION)
	mv bin/geas "bin/geas-$(GEAS_VERSION)"
else
GEAS_DEP :=
endif

build: $(GEAS_DEP)
	mkdir -p bytecode
	$(GEAS) -f -check asm/main.eas
	$(GEAS) -f -check asm/ctor.eas
	$(GEAS) -a -no-nl -o bytecode/leansphincs.hex asm/main.eas
	$(GEAS) -a -no-nl -o bytecode/leansphincs_initcode.hex asm/ctor.eas

fmt: $(GEAS_DEP)
	$(GEAS) -f -w asm/main.eas
	$(GEAS) -f -w asm/ctor.eas

check: $(GEAS_DEP)
	$(GEAS) -f -check asm/main.eas
	$(GEAS) -f -check asm/ctor.eas
	@tmp=$$(mktemp -d) || exit 1; trap 'rm -rf "$$tmp"' EXIT; \
	err=$$($(GEAS) -a -no-nl -o "$$tmp/main.hex" asm/main.eas 2>&1) || { printf '%s\n' "$$err" >&2; exit 1; }; \
	test -z "$$err" || { printf '%s\n' "$$err" >&2; exit 1; }; \
	err=$$($(GEAS) -a -no-nl -o "$$tmp/ctor.hex" asm/ctor.eas 2>&1) || { printf '%s\n' "$$err" >&2; exit 1; }; \
	test -z "$$err" || { printf '%s\n' "$$err" >&2; exit 1; }; \
	cmp -s "$$tmp/main.hex" bytecode/leansphincs.hex || { echo "bytecode/leansphincs.hex is out of date; run 'make build'" >&2; exit 1; }; \
	cmp -s "$$tmp/ctor.hex" bytecode/leansphincs_initcode.hex || { echo "bytecode/leansphincs_initcode.hex is out of date; run 'make build'" >&2; exit 1; }

test: check
	forge test

clean:
	rm -f "bin/geas-$(GEAS_VERSION)"
	rm -rf out cache
