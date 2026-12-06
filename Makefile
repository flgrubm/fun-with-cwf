.PHONY: all clean profile

all:
	agda --build-library

clean:
	rm -rf _build
	find . -name '*.agdai' -delete

profile: clean
	agda --build-library --profile=modules 2>&1 | tee profile.log
